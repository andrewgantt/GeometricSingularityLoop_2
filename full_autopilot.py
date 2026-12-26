import os, re, sys, json, subprocess, pathlib
from datetime import datetime

REPO_DIR = pathlib.Path(os.path.expanduser("~/Desktop/GeometricSingularityLoop"))
STATUS_FILE = pathlib.Path("/tmp/lean_autopilot_status.json")
LOG_FILE = pathlib.Path("/tmp/lean_autopilot.log")
os.chdir(REPO_DIR)

def sync_clipboard(text: str):
    subprocess.run(["pbcopy"], input=text, text=True, check=False)

def log_event(msg: str, state: dict):
    ts = datetime.now().strftime("%H:%M:%S")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    with LOG_FILE.open("a") as f:
        f.write(line + "\n")
    state["last_update"] = ts
    state["last_message"] = msg
    STATUS_FILE.write_text(json.dumps(state, indent=2))

def ask_gemini_cli(prompt: str) -> str:
    res = subprocess.run(["/Applications/Antigravity.app/Contents/Resources/app/bin/antigravity", "chat", "-m", "agent", "-p", prompt], capture_output=True, text=True, env={**os.environ, "GEMINI_CLI_TRUST_WORKSPACE": "true", "PATH": os.path.expanduser("~/.local/node/bin") + ":" + os.environ.get("PATH", "")})
    if res.returncode != 0:
        raise RuntimeError(res.stderr.strip() or res.stdout.strip())
    return res.stdout

def audit_build(module_name: str, file_path: pathlib.Path, batch_mode: str = "1"):
    res = subprocess.run(
        ["lake", "build", f"GeometricSingularityLoop.{module_name}"],
        capture_output=True, text=True
    )
    combined = res.stdout + "\n" + res.stderr
    src = file_path.read_text() if file_path.exists() else ""

    sorries = len(re.findall(r'\bsorry\b', src))
    axioms = len(re.findall(r'^\s*axiom\b', src, re.M))
    errors = [l for l in combined.splitlines() if "error:" in l]
    warnings = [l for l in combined.splitlines() if "warning:" in l]

    cascade_markers = [
        "does not exist", "failed to synthesize",
        "environment already contains", "unknown module prefix"
    ]
    is_cascade = any(any(m in e for m in cascade_markers) for e in errors)
    files_hit = {e.split(":")[1].strip() for e in errors if len(e.split(":")) > 2}

    if not errors and not warnings and sorries == 0 and axioms == 0 and res.returncode == 0:
        msg = f"Status: PASS | {module_name} verified & pushed | Batch solve idle (0 errors, 0 warnings, 0 sorry)"
        sync_clipboard(msg)
        return True, msg, is_cascade

    report = []
    if is_cascade or (len(errors) >= 4 and len(files_hit) == 1):
        report.append("BATCH_SOLVE_WARNING: Cascading/coupled errors detected! Prioritize ROOT CAUSE #1 (or set BATCH_SOLVE_MODE=0).")
    report.append(f"BATCH_SOLVE_ACTIVE (MODE={batch_mode}): {len(errors)} error(s), {len(warnings)} warning(s), {sorries} sorry(s), {axioms} axiom(s)")

    lines = combined.splitlines()
    shown = 0
    for i, l in enumerate(lines):
        if "error:" in l or "warning:" in l:
            report.append("\n".join(lines[i:min(i+10, len(lines))]))
            shown += 1
            if (batch_mode == "0" or is_cascade) and shown >= 2:
                if is_cascade:
                    report.append("[Truncated remaining cascading errors — fix root cause above first]")
                break

    full_diag = "\n".join(report)
    sync_clipboard(full_diag)
    return False, full_diag, is_cascade

def register_import(module_name: str):
    root = pathlib.Path("GeometricSingularityLoop.lean")
    lines = root.read_text().splitlines()
    mod_line = f"public import GeometricSingularityLoop.{module_name}"
    if not any(f"GeometricSingularityLoop.{module_name}" in l for l in lines):
        last_idx = max((i for i, l in enumerate(lines) if re.match(r'^\s*(public\s+)?import\b', l)), default=0)
        reordered = lines[:last_idx + 1] + [mod_line] + lines[last_idx + 1:]
        root.write_text("\n".join(reordered) + "\n")

def verify_and_push(module_name: str, file_path: pathlib.Path, state: dict, next_target: str | None = None):
    log_event(f"[{module_name}] Running lake build, Main.lean #print axioms audit, PROOF_STATUS.md update & git push...", state)
    cmd = [sys.executable, str(REPO_DIR / "scripts" / "update_proof_status.py")]
    if next_target:
        cmd.extend(["--next-target", next_target])
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        state["axiom_gate"] = "FAIL"
        raise RuntimeError(
            f"Verification / PROOF_STATUS.md gate failed:\n{res.stdout}\n{res.stderr}"
        )
    state["axiom_gate"] = "PASS (Standard axioms only)"
    subprocess.run(["git", "add", "-A"], check=True)
    subprocess.run(
        ["git", "commit", "-m", f"Autopilot: verify {module_name} (sorry-free, standard axioms) & update PROOF_STATUS.md"],
        check=True,
    )
    push_res = subprocess.run(["git", "push"], capture_output=True, text=True)
    if push_res.returncode == 0:
        log_event(f"[{module_name}] Verified, updated PROOF_STATUS.md, and pushed to GitHub cleanly!", state)
    else:
        log_event(f"[{module_name}] Committed locally with PROOF_STATUS.md (git push note: {push_res.stderr.strip()[:80]})", state)

def run_daemon(total_modules: int = 10, max_iters: int = 8):
    LOG_FILE.write_text("")
    state = {
        "phase": "RUNNING",
        "batch_mode": os.environ.get("BATCH_SOLVE_MODE", "1"),
        "current_module": "",
        "attempt": 0,
        "max_iters": max_iters,
        "cascade_warning": False,
        "completed": [],
        "failed": [],
        "axiom_gate": "PENDING",
        "last_update": "",
        "last_message": "Start-to-finish daemon active..."
    }
    STATUS_FILE.write_text(json.dumps(state, indent=2))

    for step in range(1, total_modules + 1):
        existing = sorted(p.stem for p in pathlib.Path("GeometricSingularityLoop").glob("*.lean"))
        mod_num = len(existing) + 1
        plan_prompt = (
            f"You are architecting Module {mod_num} of the Lean 4 + Mathlib v4.37 repository GeometricSingularityLoop. "
            f"Recent modules: {', '.join(existing[-12:])}. "
            "Propose the next single, self-contained, sorry-free Lean 4 module advancing the unconditional Paley-Wiener / "
            "Guinand-Weil explicit formula and Riemann Hypothesis closure. "
            "Reply ONLY with valid JSON: {\"module\": \"CamelCaseModuleName\", \"spec\": \"exact mathematical and Lean 4 specification\", \"context\": [\"GeometricSingularityLoop/File1.lean\", \"GeometricSingularityLoop/File2.lean\"]}"
        )
        plan_raw = ask_gemini_cli(plan_prompt)
        m_json = re.search(r"\{.*\}", plan_raw, re.S)
        plan = json.loads(m_json.group(0))
        mod = plan["module"]
        state["current_module"] = mod
        file_path = pathlib.Path(f"GeometricSingularityLoop/{mod}.lean")

        context_blob = "\n\n".join(
            f"=== {cf} ===\n{pathlib.Path(cf).read_text()}"
            for cf in plan.get("context", []) if pathlib.Path(cf).exists()
        )
        prompt = (
            f"Write Lean 4 + Mathlib v4.37 module GeometricSingularityLoop.{mod}. "
            f"Never use `sorry` or custom `axiom`. Output ONLY ```lean ... ``` code.\n"
            f"Specification: {plan['spec']}\n\nContext:\n{context_blob}"
        )
        history = [prompt]
        solved = False

        for attempt in range(1, max_iters + 1):
            state["attempt"] = attempt
            log_event(f"[{mod}] Iteration {attempt}/{max_iters}: generating & compiling...", state)
            out = ask_gemini_cli("\n\n".join(history))
            m = re.search(r"```lean\s*(.*?)```", out, re.S)
            code = m.group(1).strip() if m else out.strip()
            file_path.write_text(code + "\n")
            register_import(mod)

            passed, diag, is_cascade = audit_build(mod, file_path, state["batch_mode"])
            state["cascade_warning"] = is_cascade
            log_event(f"[{mod}] {diag.splitlines()[0]}", state)
            with LOG_FILE.open("a") as f:
                f.write(diag + "\n")

            if passed:
                verify_and_push(mod, file_path, state)
                state["completed"].append(mod)
                solved = True
                break
            history.append(f"Previous code:\n```lean\n{code}\n```\nCompiler diagnostics:\n{diag}\nFix all errors cleanly.")

        if not solved:
            state["failed"].append(mod)
            state["phase"] = "HALTED_ON_MODULE"
            log_event(f"[{mod}] Halted after {max_iters} attempts.", state)
            return False

    state["phase"] = "COMPLETE"
    log_event("All autonomous modules built, verified, and pushed to GitHub!", state)
    return True

if __name__ == "__main__":
    sys.exit(0 if run_daemon(total_modules=10) else 1)
