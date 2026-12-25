#!/usr/bin/env python3
import json
import os
import sys
import time
from datetime import datetime
from pathlib import Path

TARGET_MODULES = 330_000
POLL_INTERVAL_SEC = 1.0

def count_olean_modules(root_dir: Path) -> int:
    total = 0
    for _, _, filenames in os.walk(root_dir):
        for fname in filenames:
            if fname.endswith(".olean"):
                total += 1
    return total

def main() -> None:
    repo_root = Path.cwd()
    lake_build_dir = repo_root / ".lake" / "build"
    scan_root = lake_build_dir if lake_build_dir.exists() else repo_root

    start_time = time.time()
    print(f"[{datetime.now().strftime('%H:%M:%S')}] Starting Live Lean 4 Module Tracker")
    print(f"Scanning directory : {scan_root}")
    print(f"Target threshold   : {TARGET_MODULES:,} modules checked\n")

    try:
        while True:
            checked = count_olean_modules(scan_root)
            elapsed = max(time.time() - start_time, 1e-6)
            rate = checked / elapsed
            pct = min((checked / TARGET_MODULES) * 100.0, 100.0)

            sys.stdout.write(
                f"\r[{datetime.now().strftime('%H:%M:%S')}] "
                f"Checked: {checked:,} / {TARGET_MODULES:,} ({pct:6.2f}%) | "
                f"Rate: {rate:,.1f} mod/s | Elapsed: {elapsed:,.1f}s   "
            )
            sys.stdout.flush()

            if checked >= TARGET_MODULES:
                print("\n")
                print("=" * 72)
                print(f"TARGET REACHED: {checked:,} modules checked (limit: {TARGET_MODULES:,}).")
                print("Halting Live Lean 4 Module Tracker cleanly.")
                print("=" * 72)

                summary = {
                    "status": "completed",
                    "target_modules": TARGET_MODULES,
                    "modules_checked": checked,
                    "elapsed_seconds": round(elapsed, 2),
                    "completed_at": datetime.now().isoformat(),
                }
                summary_path = repo_root / "lean_module_tracker_330k_summary.json"
                summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
                print(f"Saved completion report to: {summary_path}")
                break

            time.sleep(POLL_INTERVAL_SEC)

    except KeyboardInterrupt:
        print("\nTracker interrupted manually before reaching 330,000 modules.")

if __name__ == "__main__":
    main()
