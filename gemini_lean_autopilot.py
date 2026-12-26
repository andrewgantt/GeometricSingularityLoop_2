import os, re, sys, json, subprocess, pathlib
from datetime import datetime
from google import genai
from google.genai import types

REPO_DIR = pathlib.Path(os.path.expanduser("~/Desktop/GeometricSingularityLoop"))
STATUS_FILE = pathlib.Path("/tmp/lean_autopilot_status.json")
LOG_FILE = pathlib.Path("/tmp/lean_autopilot.log")
CLIP_FILE = pathlib.Path("/tmp/lean_autopilot_clip.txt")
os.chdir(REPO_DIR)

if not os.environ.get("GEMINI_API_KEY"):
    print("ERROR: Set GEMINI_API_KEY first: export GEMINI_API_KEY='your_key'")
    sys.exit(1)

client = genai.Client()
MODEL = "gemini-2.5-pro"

SYSTEM_PROMPT = """You are an expert Lean 4 + Mathlib v4.37 formalization engineer working on the GeometricSingularityLoop repository.
Rules:
1. Never use `sorry` or custom `axiom` declarations.
2. Output ONLY valid Lean 4 code wrapped in ```lean ... ``` fences—no prose.
3. Keep proofs modular, clean, and warning-free.
"""

def sync_clipboard(text: str):
    CLIP_FILE.write_text(text)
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
        msg = f"Status: PASS | {module_name} built cleanly | Batch solve idle (0 errors, 0 warnings, 0 sorry)"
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

def run_axiom_gate(state: dict):
    log_event("Running full workspace + Main.lean #print axioms audit...", state)
    b = subprocess.run(["lake", "build"], capture_output=True, text=True)
    a = subprocess.run(["lake", "env", "lean", "Main.lean"], capture_output=True, text=True)
    combined = b.stdout + "\n" + b.stderr + "\n" + a.stdout + "\n" + a.stderr
    non_std = []
    axiom_lines = []
    for l in combined.splitlines():
        if "depends on axioms:" in l:
            axiom_lines.append(l)
            ax_part = l.split("depends on axioms:")[1].strip()
            found = set(ax_part.replace("[", "").replace("]", "").replace(",", " ").split())
            extra = found - {"propext", "Classical.choice", "Quot.sound"}
            if extra:
                non_std.append((l, list(extra)))
    errors = [l for l in combined.splitlines() if "error:" in l]
    if not errors and not non_std:
        state["axiom_gate"] = "PASS (Standard axioms only)"
        summary = "Status: PASS | Full workspace & Main.lean axiom audit clean (standard axioms only)\n" + "\n".join(axiom_lines[-10:])
        sync_clipboard(summary)
        log_event("AXIOM GATE PASS: Copied verified axiom summary to clipboard.", state)
        return True
    state["axiom_gate"] = f"FAIL ({len(errors)} errors, {len(non_std)} non-standard axioms)"
    fail_msg = f"BATCH_SOLVE_TRIGGERED (AXIOM GATE): {state['axiom_gate']}\n" + "\n".join(errors[:5])
    sync_clipboard(fail_msg)
    log_event(fail_msg.splitlines()[0], state)
    return False

def solve_queue(queue: list[dict], max_iters: int = 8):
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
        "last_message": "Starting autopilot queue..."
    }
    STATUS_FILE.write_text(json.dumps(state, indent=2))

    for item in queue:
        mod = item["module"]
        state["current_module"] = mod
        state["cascade_warning"] = False
        file_path = pathlib.Path(f"GeometricSingularityLoop/{mod}.lean")
        context_blob = "\n\n".join(
            f"=== {cf} ===\n{pathlib.Path(cf).read_text()}"
            for cf in item["context"] if pathlib.Path(cf).exists()
        )
        prompt = f"Target module: GeometricSingularityLoop.{mod}\nSpecification:\n{item['spec']}\n\nExisting repository context:\n{context_blob}"
        history = [prompt]
        solved = False

        for attempt in range(1, max_iters + 1):
            state["attempt"] = attempt
            log_event(f"[{mod}] Iteration {attempt}/{max_iters}: querying Gemini...", state)
            resp = client.models.generate_content(
                model=MODEL,
                contents="\n\n".join(history),
                config=types.GenerateContentConfig(system_instruction=SYSTEM_PROMPT, temperature=0.1),
            )
            m = re.search(r"```lean\s*(.*?)```", resp.text, re.S)
            code = m.group(1).strip() if m else resp.text.strip()
            file_path.write_text(code + "\n")
            register_import(mod)

            passed, diag, is_cascade = audit_build(mod, file_path, state["batch_mode"])
            state["cascade_warning"] = is_cascade
            log_event(f"[{mod}] Build result -> {diag.splitlines()[0]} (copied to clipboard)", state)
            with LOG_FILE.open("a") as f:
                f.write(diag + "\n")

            if passed:
                subprocess.run(["git", "add", str(file_path), "GeometricSingularityLoop.lean"], check=False)
                subprocess.run(["git", "commit", "-m", f"Autopilot: verify {mod} (sorry-free)"], check=False)
                state["completed"].append(mod)
                solved = True
                break
            history.append(f"Previous code:\n```lean\n{code}\n```\nCompiler diagnostics:\n{diag}\nFix all errors and warnings cleanly.")

        if not solved:
            state["failed"].append(mod)
            state["phase"] = "HALTED_ON_MODULE"
            log_event(f"[{mod}] Halted after {max_iters} attempts (last error on clipboard).", state)
            return False

    run_axiom_gate(state)
    state["phase"] = "COMPLETE"
    log_event("All queued modules finished!", state)
    return True

if __name__ == "__main__":
    QUEUE = [
        {
            "module": "VerticalContourPrimeArchimedeanBridge",
            "spec": (
                "Define the vertical contour difference on GuinandWeilBox (right edge Re = 1/2 + σ₀ minus left edge Re = 1/2 - σ₀), "
                "prove the reflection symmetry across Re(s) = 1/2 using riemannXi_one_sub, and connect the vertical contour "
                "integral to explicitArchimedeanTrace and explicitPrimeOrbitTrace in mkPaleyWienerTruncatedResidueFromContour."
            ),
            "context": [
                "GeometricSingularityLoop/ZetaFunctionalBridge.lean",
                "GeometricSingularityLoop/CauchyContourResidueBridge.lean",
                "GeometricSingularityLoop/ZetaLogDerivHorizontalBound.lean",
            ],
        },
        {
            "module": "UnconditionalPaleyWienerContourClosure",
            "spec": (
                "Combine VerticalContourPrimeArchimedeanBridge and PaleyWienerTruncatedResidue.tendsto_finiteZeroSpectralSum "
                "to assemble the unconditional Paley-Wiener explicit formula limit and wire it into PaleyWienerPositivityBridge."
            ),
            "context": [
                "GeometricSingularityLoop/ContourWeilExplicitFormula.lean",
                "GeometricSingularityLoop/PaleyWienerPositivityBridge.lean",
                "GeometricSingularityLoop/VerticalContourPrimeArchimedeanBridge.lean",
            ],
        },
    ]
    sys.exit(0 if solve_queue(QUEUE) else 1)
