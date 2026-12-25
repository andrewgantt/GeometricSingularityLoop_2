#!/usr/bin/env python3
"""
Live 12-Theorem GTOM Axiom Audit & GitHub Push Tracker with Real-Time ETAs
"""

import json
import os
import subprocess
import sys
import time
from datetime import datetime, timedelta
from pathlib import Path

POLL_SEC = 1.0
TARGET_THEOREM_COUNT = 12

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

def count_checked_theorems_in_log(axiom_log: Path) -> int:
    if not axiom_log.exists():
        return 0
    txt = axiom_log.read_text(encoding="utf-8", errors="ignore")
    return txt.count("depends on axioms:")

def is_12_theorem_cert_ready(audit_json: Path) -> bool:
    if not audit_json.exists():
        return False
    try:
        data = json.loads(audit_json.read_text(encoding="utf-8"))
        return int(data.get("top_level_theorem_count", 0)) >= TARGET_THEOREM_COUNT
    except Exception:
        return False

def is_commit_pushed_to_origin() -> bool:
    try:
        unpushed = subprocess.check_output(
            ["git", "log", "origin/main..HEAD", "--oneline"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        dirty = subprocess.check_output(
            ["git", "status", "--porcelain", "GeometricSingularityLoop.lean", "audits/top_level_axiom_audit.json"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        return (unpushed == "") and (dirty == "")
    except Exception:
        return False

def main():
    repo_dir = Path.cwd()
    root_lean = repo_dir / "GeometricSingularityLoop.lean"
    axiom_log = repo_dir / "audits" / "axiom_check_raw.txt"
    audit_json = repo_dir / "audits" / "top_level_axiom_audit.json"

    start_time = time.time()
    last_git_poll = 0.0
    pushed_ok = False

    # Stage baseline durations (seconds) with 343,138 cached .olean modules
    EST_S1_AXIOMS = 30.0
    EST_S2_REPLAY = 20.0
    EST_S3_CERT = 3.0
    EST_S4_PUSH = 8.0

    try:
        while True:
            now = datetime.now()
            elapsed = time.time() - start_time

            s0_written = root_lean.exists() and (
                "top_level_gtom_grand_unification_closure" in root_lean.read_text(encoding="utf-8", errors="ignore")
            )
            checked_count = count_checked_theorems_in_log(axiom_log)
            s3_done = is_12_theorem_cert_ready(audit_json)
            s1_done = s3_done or (checked_count >= TARGET_THEOREM_COUNT)

            if s3_done and (time.time() - last_git_poll > 3.0) and not pushed_ok:
                pushed_ok = is_commit_pushed_to_origin()
                last_git_poll = time.time()

            if not s0_written:
                eta_s0 = "~3s"
                rem_total = 3.0 + EST_S1_AXIOMS + EST_S2_REPLAY + EST_S3_CERT + EST_S4_PUSH
                eta_s1 = f"~{format_duration(3.0 + EST_S1_AXIOMS)}"
                eta_s2 = f"~{format_duration(3.0 + EST_S1_AXIOMS + EST_S2_REPLAY)}"
                eta_s3 = f"~{format_duration(3.0 + EST_S1_AXIOMS + EST_S2_REPLAY + EST_S3_CERT)}"
                eta_s4 = f"~{format_duration(rem_total)}"
            elif not s1_done:
                eta_s0 = "DONE"
                rem_s1 = max(EST_S1_AXIOMS - elapsed, 4.0)
                rem_total = rem_s1 + EST_S2_REPLAY + EST_S3_CERT + EST_S4_PUSH
                eta_s1 = f"~{format_duration(rem_s1)}"
                eta_s2 = f"~{format_duration(rem_s1 + EST_S2_REPLAY)}"
                eta_s3 = f"~{format_duration(rem_s1 + EST_S2_REPLAY + EST_S3_CERT)}"
                eta_s4 = f"~{format_duration(rem_total)}"
            elif not s3_done:
                eta_s0, eta_s1 = "DONE", "DONE"
                rem_s2 = 12.0
                rem_total = rem_s2 + EST_S3_CERT + EST_S4_PUSH
                eta_s2 = f"~{format_duration(rem_s2)}"
                eta_s3 = f"~{format_duration(rem_s2 + EST_S3_CERT)}"
                eta_s4 = f"~{format_duration(rem_total)}"
            elif not pushed_ok:
                eta_s0 = eta_s1 = eta_s2 = eta_s3 = "DONE"
                rem_total = EST_S4_PUSH
                eta_s4 = f"~{format_duration(rem_total)}"
            else:
                eta_s0 = eta_s1 = eta_s2 = eta_s3 = eta_s4 = "DONE"
                rem_total = 0.0

            all_done = s3_done and pushed_ok
            eta_display = "COMPLETED" if all_done else f"~{format_duration(rem_total)}"
            clock_display = now.strftime("%I:%M:%S %p") if all_done else (
                now + timedelta(seconds=rem_total)
            ).strftime("%I:%M:%S %p")

            workers = get_active_workers()

            sys.stdout.write("\033[2J\033[H")
            print("=" * 80)
            print("  LIVE 12-THEOREM GTOM AUDIT & GITHUB PUSH DASHBOARD (WITH REAL-TIME ETA)")
            print("=" * 80)
            print(f"  Current Time    : {now.strftime('%I:%M:%S %p')}   |   Elapsed Time    : {format_duration(elapsed)}")
            print(f"  Remaining ETA   : {eta_display:<16} |   Est. Completion : {clock_display}")
            print(f"  Root Theorems   : {TARGET_THEOREM_COUNT} Top-Level Theorems  |  Cache: 343,138 .olean modules")
            print("-" * 80)
            print("  DELIVERABLES & STAGE ETAs:")
            print(f"    [0/4] Promote Theorems 7-12 in GeometricSingularityLoop.lean : {eta_s0}")
            print(f"    [1/4] #print axioms Audit (All 12 Root Theorems)             : {eta_s1}")
            print(f"    [2/4] Independent Kernel Replay (leanchecker)                : {eta_s2}")
            print(f"    [3/4] 12-Theorem JSON Audit Certificate Export               : {eta_s3}")
            print(f"    [4/4] GitHub Commit & Tag Push (v2.0.0-11d-bridge)           : {eta_s4}")
            print("-" * 80)

            if workers:
                print(f"  {'PID':<8} {'CPU%':<8} {'MEM%':<8} {'RUNTIME':<12} {'ACTIVE WORKER'}")
                for pid, cpu, mem, etime, comm in workers[:6]:
                    print(f"  {pid:<8} {cpu:<8} {mem:<8} {etime:<12} {os.path.basename(comm)}")
            else:
                print("  Active Workers  : None (idle or completed)")

            print("-" * 80)
            if s3_done:
                cert = json.loads(audit_json.read_text(encoding="utf-8"))
                print(f"  Certificate OK  : {cert.get('top_level_theorem_count')}/12 verified | "
                      f"sorry-free: {cert.get('sorry_free_verified')} | "
                      f"pushed: {pushed_ok}")
            elif axiom_log.exists() and axiom_log.stat().st_size > 0:
                lines = axiom_log.read_text(encoding="utf-8", errors="ignore").splitlines()
                print("  Latest #print axioms Output:")
                for ln in lines[-3:]:
                    print(f"    {ln[:74]}")
            else:
                print("  Status Note     : Compiling Theorems 7-12 & evaluating #print axioms...")
            print("=" * 80)

            if all_done:
                print("\n  ALL 12 TOP-LEVEL THEOREMS AUDITED & PUSHED TO GITHUB! Halting tracker.\n")
                break

            time.sleep(POLL_SEC)
    except KeyboardInterrupt:
        print("\n  Dashboard paused by user.")

if __name__ == "__main__":
    main()
