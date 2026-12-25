#!/usr/bin/env python3
import os
import re
import subprocess
from collections import defaultdict
from pathlib import Path

def resolve_lean_env(repo: Path):
    tc_file = repo / "lean-toolchain"
    tc_name = tc_file.read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "--")
    lean_bin = Path.home() / ".elan" / "toolchains" / tc_name / "bin" / "lean"
    if not lean_bin.exists():
        for cand in (Path.home() / ".elan" / "toolchains").rglob("bin/lean"):
            lean_bin = cand
            break

    lp_parts = [str(repo / ".lake" / "build" / "lib" / "lean")]
    pkg_dir = repo / ".lake" / "packages"
    if pkg_dir.exists():
        for lib in pkg_dir.glob("*/.lake/build/lib/lean"):
            lp_parts.append(str(lib))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lp_parts)
    return str(lean_bin), env

def main():
    repo = Path.cwd()
    lean_bin, env = resolve_lean_env(repo)

    submods = sorted((repo / "GeometricSingularityLoop").glob("*.lean"))
    targets = submods + [repo / "GeometricSingularityLoop.lean"]

    clean_count = 0
    errors_by_sig = defaultdict(list)
    warnings_by_sig = defaultdict(list)
    failing_files = {}

    diag_re = re.compile(r"^([^:\n]+):(\d+):(\d+):\s*(error|warning):\s*(.+)$")

    for src in targets:
        rel = src.relative_to(repo)
        olean = repo / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)

        proc = subprocess.run(
            [lean_bin, "-o", str(olean), str(rel)],
            env=env,
            capture_output=True,
            text=True,
        )
        out = (proc.stdout + "\n" + proc.stderr).strip()

        file_errs = []
        for line in out.splitlines():
            m = diag_re.match(line.strip())
            if m:
                fpath, lno, col, kind, msg = m.groups()
                entry = f"  {fpath}:{lno}:{col}: {msg}"
                if kind == "error":
                    errors_by_sig[msg].append((fpath, int(lno), entry))
                    file_errs.append(int(lno))
                else:
                    warnings_by_sig[msg].append((fpath, int(lno), entry))

        if proc.returncode == 0 and not file_errs:
            clean_count += 1
        else:
            failing_files[str(rel)] = sorted(set(file_errs))

    report_lines = []
    report_lines.append(
        f"STATUS: {clean_count}/{len(targets)} CLEAN | "
        f"{len(warnings_by_sig)} WARN | {len(errors_by_sig)} FAIL\n"
    )

    for idx, (sig, items) in enumerate(errors_by_sig.items(), 1):
        mods = sorted({Path(x[0]).stem for x in items})
        report_lines.append(f"[ERR {idx}] ({len(mods)} mod(s): {', '.join(mods)})")
        for _, _, entry in items[:4]:
            report_lines.append(entry)
        report_lines.append("")

    for idx, (sig, items) in enumerate(warnings_by_sig.items(), 1):
        mods = sorted({Path(x[0]).stem for x in items})
        report_lines.append(f"[WARN {idx}] ({len(mods)} mod(s): {', '.join(mods)})")
        for _, _, entry in items[:3]:
            report_lines.append(entry)
        report_lines.append("")

    for fpath in list(failing_files.keys())[:3]:
        p = repo / fpath
        if p.exists():
            src_lines = p.read_text(encoding="utf-8", errors="ignore").splitlines()
            report_lines.append(f"=== SOURCE CONTEXT: {fpath} ({len(src_lines)} lines) ===")
            for i, ln in enumerate(src_lines[:60], 1):
                report_lines.append(f"{i:2d}: {ln}")
            report_lines.append("")

    report = "\n".join(report_lines).strip()
    print(report)

    try:
        subprocess.run(["pbcopy"], input=report, text=True, check=True)
        print("\n[Copied full diagnostic report to macOS clipboard — press Cmd+V to paste!]")
    except Exception:
        pass

if __name__ == "__main__":
    main()
