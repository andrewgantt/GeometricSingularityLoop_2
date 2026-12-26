import os, json, time, subprocess, pathlib

STATUS_FILE = pathlib.Path("/tmp/lean_autopilot_status.json")
LOG_FILE = pathlib.Path("/tmp/lean_autopilot.log")

while True:
    os.system("clear")
    lines_out = [
        "=================================================================",
        "  GEOMETRIC SINGULARITY LOOP — LIVE LEAN 4 AUTOPILOT WATCHER",
        "=================================================================",
    ]
    if STATUS_FILE.exists():
        try:
            s = json.loads(STATUS_FILE.read_text())
            lines_out.extend([
                f"  Phase          : {s.get('phase')}",
                f"  Batch Mode     : {s.get('batch_mode')}  (1=ON, 0=Single-Error)",
                f"  Active Module  : {s.get('current_module')}  (Attempt {s.get('attempt')}/{s.get('max_iters')})",
                f"  Cascade Alert  : {'BATCH_SOLVE_WARNING — Cascading Errors' if s.get('cascade_warning') else 'OK'}",
                f"  Completed      : {', '.join(s.get('completed', [])) or 'None yet'}",
                f"  Axiom Gate     : {s.get('axiom_gate')}",
                f"  Last Update    : {s.get('last_update')} — {s.get('last_message')}",
            ])
        except Exception:
            lines_out.append("  Reading status...")
    else:
        lines_out.append("  Waiting for gemini_lean_autopilot.py to start...")
    lines_out.extend([
        "-----------------------------------------------------------------",
        "  RECENT BUILD & DIAGNOSTIC TAIL (AUTO-COPIED TO CLIPBOARD):",
        "-----------------------------------------------------------------",
    ])
    if LOG_FILE.exists():
        for l in LOG_FILE.read_text().splitlines()[-16:]:
            lines_out.append("  " + l)
    lines_out.append("=================================================================")
    screen = "\n".join(lines_out)
    print(screen)
    subprocess.run(["pbcopy"], input=screen, text=True, check=False)
    print("  [Watcher snapshot synced to macOS clipboard | Ctrl+C to exit]")
    time.sleep(1.5)
