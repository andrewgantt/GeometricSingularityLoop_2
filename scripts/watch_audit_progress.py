#!/usr/bin/env python3
"""
Live Top-Level Axiom Audit & Kernel Replay Tracker with Deliverable ETAs
"""

import os
import subprocess
import sys
import time
from datetime import datetime, timedelta
from pathlib import Path

POLL_SEC = 1.0
EST_TARGET_OLEANS = 330_000  # Baseline compiled Mathlib + project target

def get_lean_process_stats():
    try:
        out = subprocess.check_output(
            ["ps", "-axo", "pid,pcpu,pmem,etime,comm"], text=True
        )
        procs = []
        for line in out.splitlines()[1:]:
            parts = line.split(None, 4)
            if len(parts) == 5 and any(k in parts[4].lower() for k in ("lean", "lake")):
                procs.append(parts)
        return procs
    except Exception:
        return []

def count_oleans(root: Path) -> int:
    if not root.exists():
        return 0
    total = 0
    for _, _, files in os.walk(root):
        for f in files:
            if f.endswith(".olean"):
                total += 1
    return total

def format_duration(seconds: float) -> str:
    if seconds <= 0:
        return "0s"
    mins, secs = divmod(int(seconds), 60)
    hrs, mins = divmod(mins, 60)
    if hrs > 0:
        return f"{hrs}h {mins:02d}m {secs:02d}s"
    if mins > 0:
        return f"{mins}m {secs:02d}s"
    return f"{secs}s"

def main():
    repo_dir = Path.cwd()
    lake_dir = repo_dir / ".lake" / "build"
    audit_json = repo_dir / "audits" / "top_level_axiom_audit.json"
    axiom_log = repo_dir / "audits" / "axiom_check_raw.txt"

    start_time = time.time()
    initial_oleans = count_oleans(lake_dir)

    try:
        while True:
            now = datetime.now()
            elapsed = max(time.time() - start_time, 1e-6)
            procs = get_lean_process_stats()
            oleans = count_oleans(lake_dir)

            # Determine active deliverable stage
            stage1_done = axiom_log.exists() and axiom_log.stat().st_size > 0
            stage3_done = audit_json.exists()
            stage2_active = stage1_done and not stage3_done and any(
                "leanchecker" in p[4].lower() for p in procs
            )

            # Calculate live compilation rate and deliverable ETAs
            delta_oleans = max(oleans - initial_oleans, 0)
            rate = delta_oleans / elapsed

            if stage3_done:
                eta_s1, eta_s2, eta_s3 = "DONE", "DONE", "DONE"
                overall_eta_str = "Completed"
                completion_clock = now.strftime("%I:%M:%S %p")
            elif stage1_done:
                eta_s1 = "DONE"
                rem_s2 = 15.0 if stage2_active else 5.0
                rem_s3 = rem_s2 + 2.0
                eta_s2 = f"~{format_duration(rem_s2)}"
                eta_s3 = f"~{format_duration(rem_s3)}"
                overall_eta_str = f"~{format_duration(rem_s3)}"
                completion_clock = (now + timedelta(seconds=rem_s3)).strftime("%I:%M:%S %p")
            else:
                remaining_oleans = max(EST_TARGET_OLEANS - oleans, 0)
                if rate > 0.5 and remaining_oleans > 0:
                    rem_s1 = remaining_oleans / rate
                    rem_s2 = rem_s1 + 15.0
                    rem_s3 = rem_s2 + 2.0
                    eta_s1 = f"~{format_duration(rem_s1)}"
                    eta_s2 = f"~{format_duration(rem_s2)}"
                    eta_s3 = f"~{format_duration(rem_s3)}"
                    overall_eta_str = f"~{format_duration(rem_s3)}"
                    completion_clock = (now + timedelta(seconds=rem_s3)).strftime("%I:%M:%S %p")
                elif oleans >= EST_TARGET_OLEANS or (len(procs) > 0 and elapsed > 10):
                    # Cache already built; evaluating #print axioms in memory
                    eta_s1 = "Evaluating (~10-45s)"
                    eta_s2 = "~1m 00s"
                    eta_s3 = "~1m 05s"
                    overall_eta_str = "~1m 05s"
                    completion_clock = (now + timedelta(seconds=65)).strftime("%I:%M:%S %p")
                else:
                    eta_s1 = "Warming up..."
                    eta_s2 = "Pending [1/3]"
                    eta_s3 = "Pending [2/3]"
                    overall_eta_str = "Calculating..."
                    completion_clock = "--:--:--"

            sys.stdout.write("\033[2J\033[H")
            print("=" * 76)
            print("  LIVE TOP-LEVEL AXIOM AUDIT & KERNEL REPLAY TRACKER (WITH ETA)")
            print("=" * 76)
            print(f"  Current Time    : {now.strftime('%I:%M:%S %p')}   |   Monitor Elapsed : {format_duration(elapsed)}")
            print(f"  Overall ETA     : {overall_eta_str:<16} |   Est. Completion : {completion_clock}")
            print(f"  Compiled .olean : {oleans:,} modules  (Session Rate: {rate:,.1f} mod/s)")
            print("-" * 76)
            print("  DELIVERABLES & STAGE ETA:")
            print(f"    [1/3] Kernel Axiom Check (axiom_check_raw.txt)    : {eta_s1}")
            print(f"    [2/3] Independent Replay (leanchecker)            : {eta_s2}")
            print(f"    [3/3] Audit Certificate  (top_level_axiom_audit)  : {eta_s3}")
            print("-" * 76)

            if procs:
                print(f"  {'PID':<8} {'CPU%':<8} {'MEM%':<8} {'RUNTIME':<12} {'ACTIVE WORKER'}")
                for pid, cpu, mem, etime, comm in procs[:6]:
                    print(f"  {pid:<8} {cpu:<8} {mem:<8} {etime:<12} {os.path.basename(comm)}")
            else:
                print("  Active Workers  : None (idle or completed)")

            print("-" * 76)
            if stage1_done:
                lines = axiom_log.read_text(encoding="utf-8", errors="ignore").splitlines()
                print("  Latest #print axioms Output:")
                for ln in lines[-4:]:
                    print(f"    {ln[:70]}")
            else:
                print("  Latest Output   : Compiling imports & evaluating #print axioms...")
            print("=" * 76)

            if stage3_done:
                print("\n  ALL DELIVERABLES COMPLETE! Halting tracker cleanly.")
                print(f"  Saved Certificate: {audit_json}\n")
                break

            time.sleep(POLL_SEC)
    except KeyboardInterrupt:
        print("\n  Tracker paused by user.")

if __name__ == "__main__":
    main()
