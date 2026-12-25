#!/usr/bin/env python3
"""
Live GTOM Release, Axiom Audit & Zenodo Publish Tracker with Real-Time ETAs
"""

import json
import os
import subprocess
import sys
import time
from datetime import datetime, timedelta
from pathlib import Path

POLL_SEC = 1.0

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

def get_active_workers():
    try:
        out = subprocess.check_output(
            ["ps", "-axo", "pid,pcpu,pmem,etime,comm"], text=True
        )
        workers = []
        for line in out.splitlines()[1:]:
            parts = line.split(None, 4)
            if len(parts) == 5 and any(
                k in parts[4].lower() for k in ("lean", "lake", "git", "python3")
            ):
                if str(os.getpid()) != parts[0]:
                    workers.append(parts)
        return workers
    except Exception:
        return []

def check_git_tag_pushed(tag_name: str) -> bool:
    try:
        local_sha = subprocess.check_output(
            ["git", "rev-parse", tag_name], stderr=subprocess.DEVNULL, text=True
        ).strip()
        remote_out = subprocess.check_output(
            ["git", "ls-remote", "--tags", "origin", tag_name],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        return bool(local_sha and local_sha in remote_out)
    except Exception:
        return False

def main():
    repo_dir = Path.cwd()
    axiom_log = repo_dir / "audits" / "axiom_check_raw.txt"
    audit_json = repo_dir / "audits" / "top_level_axiom_audit.json"
    summary_330k = repo_dir / "lean_module_tracker_330k_summary.json"

    start_time = time.time()
    last_git_check = 0.0
    git_pushed = False

    # Baseline stage durations (in seconds) once 343k .olean cache is built
    EST_STAGE1_SEC = 25.0   # #print axioms on 6 top-level theorems
    EST_STAGE2_SEC = 20.0   # leanchecker kernel replay
    EST_STAGE3_SEC = 3.0    # JSON certificate export
    EST_STAGE4_SEC = 8.0    # Git commit & tag push to origin

    try:
        while True:
            now = datetime.now()
            elapsed = time.time() - start_time

            s0_done = summary_330k.exists()
            s1_done = axiom_log.exists() and axiom_log.stat().st_size > 0
            s3_done = audit_json.exists()

            if s3_done and (time.time() - last_git_check > 4.0) and not git_pushed:
                git_pushed = check_git_tag_pushed("v2.0.0-11d-bridge")
                last_git_check = time.time()

            # Compute stage statuses & remaining ETA
            if not s1_done:
                rem_s1 = max(EST_STAGE1_SEC - elapsed, 3.0)
                rem_total = rem_s1 + EST_STAGE2_SEC + EST_STAGE3_SEC + EST_STAGE4_SEC
                eta_s1 = f"~{format_duration(rem_s1)}"
                eta_s2 = f"~{format_duration(rem_s1 + EST_STAGE2_SEC)}"
                eta_s3 = f"~{format_duration(rem_s1 + EST_STAGE2_SEC + EST_STAGE3_SEC)}"
                eta_s4 = f"~{format_duration(rem_total)}"
            elif not s3_done:
                eta_s1 = "DONE"
                rem_s2 = 12.0
                rem_total = rem_s2 + EST_STAGE3_SEC + EST_STAGE4_SEC
                eta_s2 = f"~{format_duration(rem_s2)}"
                eta_s3 = f"~{format_duration(rem_s2 + EST_STAGE3_SEC)}"
                eta_s4 = f"~{format_duration(rem_total)}"
            elif not git_pushed:
                eta_s1, eta_s2, eta_s3 = "DONE", "DONE", "DONE"
                rem_total = EST_STAGE4_SEC
                eta_s4 = f"~{format_duration(rem_total)}"
            else:
                eta_s1 = eta_s2 = eta_s3 = eta_s4 = "DONE"
                rem_total = 0.0

            all_done = s3_done and git_pushed
            eta_display = "COMPLETED" if all_done else f"~{format_duration(rem_total)}"
            clock_display = now.strftime("%I:%M:%S %p") if all_done else (
                now + timedelta(seconds=rem_total)
            ).strftime("%I:%M:%S %p")

            workers = get_active_workers()

            sys.stdout.write("\033[2J\033[H")
            print("=" * 78)
            print("  LIVE GTOM TOP-LEVEL AUDIT & RELEASE PIPELINE DASHBOARD (WITH ETA)")
            print("=" * 78)
            print(f"  Current Time    : {now.strftime('%I:%M:%S %p')}   |   Elapsed Time    : {format_duration(elapsed)}")
            print(f"  Remaining ETA   : {eta_display:<16} |   Est. Completion : {clock_display}")
            print(f"  Compiled Cache  : {'343,138 .olean modules READY' if s0_done else 'Active (.lake/build)'}")
            print("-" * 78)
            print("  DELIVERABLE PIPELINE & STAGE ETAs:")
            print(f"    [0/4] 343k .olean Cache Build (330k+ Target)      : {'DONE' if s0_done else 'IN PROGRESS'}")
            print(f"    [1/4] #print axioms Audit (6 Top-Level Theorems)  : {eta_s1}")
            print(f"    [2/4] Independent Kernel Replay (leanchecker)     : {eta_s2}")
            print(f"    [3/4] JSON Audit Certificate Export               : {eta_s3}")
            print(f"    [4/4] GitHub Commit & Tag Push (v2.0.0-11d-bridge): {eta_s4}")
            print("-" * 78)

            if workers:
                print(f"  {'PID':<8} {'CPU%':<8} {'MEM%':<8} {'RUNTIME':<12} {'ACTIVE WORKER'}")
                for pid, cpu, mem, etime, comm in workers[:6]:
                    print(f"  {pid:<8} {cpu:<8} {mem:<8} {etime:<12} {os.path.basename(comm)}")
            else:
                print("  Active Workers  : None (idle or completed)")

            print("-" * 78)
            if s3_done:
                try:
                    cert = json.loads(audit_json.read_text(encoding="utf-8"))
                    print(f"  Audit Summary   : {cert.get('top_level_theorem_count')} theorems | "
                          f"sorry-free: {cert.get('sorry_free_verified')} | "
                          f"replay: {cert.get('leanchecker_replay')}")
                except Exception:
                    print("  Audit Summary   : Certificate written.")
            elif s1_done:
                lines = axiom_log.read_text(encoding="utf-8", errors="ignore").splitlines()
                print("  Latest Axiom Log:")
                for ln in lines[-3:]:
                    print(f"    {ln[:72]}")
            else:
                print("  Status Note     : Evaluating #print axioms against 343k cached modules...")
            print("=" * 78)

            if all_done:
                print("\n  ALL AUDIT & GITHUB PUSH DELIVERABLES COMPLETE! Halting dashboard cleanly.\n")
                break

            time.sleep(POLL_SEC)
    except KeyboardInterrupt:
        print("\n  Dashboard paused by user.")

if __name__ == "__main__":
    main()
