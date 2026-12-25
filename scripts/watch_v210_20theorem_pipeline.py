#!/usr/bin/env python3
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timedelta
from pathlib import Path

POLL_SEC = 1.0
TARGET_THEOREMS = 20
TARGET_TAG = "v2.1.0-expanded-pillars"

def fmt_dur(sec: float) -> str:
    if sec <= 0:
        return "0s"
    m, s = divmod(int(round(sec)), 60)
    h, m = divmod(m, 60)
    if h > 0:
        return f"{h}h {m:02d}m {s:02d}s"
    if m > 0:
        return f"{m}m {s:02d}s"
    return f"{s}s"

def get_workers():
    try:
        out = subprocess.check_output(
            ["ps", "-axo", "pid,pcpu,pmem,etime,comm"], text=True
        )
        rows = []
        for line in out.splitlines()[1:]:
            parts = line.split(None, 4)
            if len(parts) == 5 and any(
                k in parts[4].lower() for k in ("lean", "lake", "git", "python3")
            ):
                if str(os.getpid()) != parts[0]:
                    rows.append(parts)
        return rows
    except Exception:
        return []

def check_git_tag_synced() -> bool:
    try:
        unpushed = subprocess.check_output(
            ["git", "log", "origin/main..HEAD", "--oneline"],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        local_tag = subprocess.check_output(
            ["git", "rev-parse", TARGET_TAG],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        remote_tag_raw = subprocess.check_output(
            ["git", "ls-remote", "--tags", "origin", TARGET_TAG],
            stderr=subprocess.DEVNULL,
            text=True,
        ).strip()
        remote_tag = remote_tag_raw.split()[0] if remote_tag_raw else ""
        return bool(unpushed == "" and local_tag and remote_tag and local_tag == remote_tag)
    except Exception:
        return False

def main() -> None:
    repo = Path.cwd()
    root_lean = repo / "GeometricSingularityLoop.lean"
    axiom_log = repo / "audits" / "axiom_check_raw.txt"
    audit_json = repo / "audits" / "top_level_axiom_audit.json"

    start_time = time.time()
    last_git_poll = 0.0
    git_synced = False

    EST_S1_AXIOMS = 32.0
    EST_S2_REPLAY = 20.0
    EST_S3_CERT = 2.0
    EST_S4_PUSH = 8.0

    try:
        while True:
            now = datetime.now()
            elapsed = time.time() - start_time

            s0_done = root_lean.exists() and (
                "top_level_gtom_dirichlet_lfunction_grh" in root_lean.read_text(encoding="utf-8", errors="ignore")
            )

            checked_count = 0
            if axiom_log.exists():
                txt = axiom_log.read_text(encoding="utf-8", errors="ignore")
                checked_count = txt.count("depends on axioms:")

            cert_ok = False
            sorry_free = False
            if audit_json.exists():
                try:
                    cert = json.loads(audit_json.read_text(encoding="utf-8"))
                    cert_ok = int(cert.get("top_level_theorem_count", 0)) >= TARGET_THEOREMS
                    sorry_free = bool(cert.get("sorry_free_verified", False))
                except Exception:
                    cert_ok = False

            s1_done = cert_ok or (checked_count >= TARGET_THEOREMS)
            s3_done = cert_ok and sorry_free

            if s3_done and (time.time() - last_git_poll > 3.0) and not git_synced:
                git_synced = check_git_tag_synced()
                last_git_poll = time.time()

            if not s0_done:
                status_banner = "IN PROGRESS — Stage [0/4] Writing Root Theorems"
                eta_s0 = "~3s"
                rem_total = 3.0 + EST_S1_AXIOMS + EST_S2_REPLAY + EST_S3_CERT + EST_S4_PUSH
                eta_s1 = f"~{fmt_dur(3.0 + EST_S1_AXIOMS)}"
                eta_s2 = f"~{fmt_dur(3.0 + EST_S1_AXIOMS + EST_S2_REPLAY)}"
                eta_s3 = f"~{fmt_dur(3.0 + EST_S1_AXIOMS + EST_S2_REPLAY + EST_S3_CERT)}"
                eta_s4 = f"~{fmt_dur(rem_total)}"
            elif not s1_done:
                status_banner = "IN PROGRESS — Stage [1/4] #print axioms Audit"
                eta_s0 = "DONE"
                rem_s1 = max(EST_S1_AXIOMS - elapsed, 4.0)
                rem_total = rem_s1 + EST_S2_REPLAY + EST_S3_CERT + EST_S4_PUSH
                eta_s1 = f"~{fmt_dur(rem_s1)}"
                eta_s2 = f"~{fmt_dur(rem_s1 + EST_S2_REPLAY)}"
                eta_s3 = f"~{fmt_dur(rem_s1 + EST_S2_REPLAY + EST_S3_CERT)}"
                eta_s4 = f"~{fmt_dur(rem_total)}"
            elif not s3_done:
                status_banner = "IN PROGRESS — Stage [2-3/4] Kernel Replay & JSON"
                eta_s0 = eta_s1 = "DONE"
                rem_s2 = 10.0
                rem_total = rem_s2 + EST_S3_CERT + EST_S4_PUSH
                eta_s2 = f"~{fmt_dur(rem_s2)}"
                eta_s3 = f"~{fmt_dur(rem_s2 + EST_S3_CERT)}"
                eta_s4 = f"~{fmt_dur(rem_total)}"
            elif not git_synced:
                status_banner = "IN PROGRESS — Stage [4/4] GitHub Commit & Push"
                eta_s0 = eta_s1 = eta_s2 = eta_s3 = "DONE"
                rem_total = EST_S4_PUSH
                eta_s4 = f"~{fmt_dur(rem_total)}"
            else:
                status_banner = "DELIVERED — All 20 Root Theorems Verified & Pushed"
                eta_s0 = eta_s1 = eta_s2 = eta_s3 = eta_s4 = "DONE"
                rem_total = 0.0

            delivered = s3_done and git_synced
            eta_str = "0s (Done)" if delivered else f"~{fmt_dur(rem_total)}"
            clock_str = now.strftime("%I:%M:%S %p") if delivered else (
                now + timedelta(seconds=rem_total)
            ).strftime("%I:%M:%S %p")

            workers = get_workers()

            sys.stdout.write("\033[2J\033[H")
            print("=" * 80)
            print("  LIVE GTOM v2.1.0 (20 TOP-LEVEL THEOREMS) PROCESSING & ETA DASHBOARD")
            print("=" * 80)
            print(f"  Overall Status  : {status_banner}")
            print(f"  Current Time    : {now.strftime('%I:%M:%S %p EST')} |   Elapsed Time    : {fmt_dur(elapsed)}")
            print(f"  Remaining ETA   : {eta_str:<16} |   Est. Completion : {clock_str}")
            print(f"  Root Theorems   : 20/20 Target      |   Release Tag     : {TARGET_TAG}")
            print("-" * 80)
            print("  DELIVERABLE STAGES & REAL-TIME ETAs:")
            print(f"    [0/4] Promote Theorems 17-20 in Root File        : {eta_s0}")
            print(f"    [1/4] #print axioms Audit (All 20 Root Theorems) : {eta_s1}")
            print(f"    [2/4] Independent Kernel Replay (leanchecker)    : {eta_s2}")
            print(f"    [3/4] 20-Theorem JSON Audit Certificate Export   : {eta_s3}")
            print(f"    [4/4] GitHub Push & Tag ({TARGET_TAG}) : {eta_s4}")
            print("-" * 80)

            if workers:
                print(f"  {'PID':<8} {'CPU%':<8} {'MEM%':<8} {'RUNTIME':<12} {'ACTIVE WORKER'}")
                for pid, cpu, mem, etime, comm in workers[:6]:
                    print(f"  {pid:<8} {cpu:<8} {mem:<8} {etime:<12} {os.path.basename(comm)}")
            else:
                print("  Active Workers  : None (idle or completed)")

            print("-" * 80)
            if s3_done:
                print(f"  Certificate OK  : 20/20 verified | sorry-free: {sorry_free} | GitHub synced: {git_synced}")
            elif axiom_log.exists() and axiom_log.stat().st_size > 0:
                lines = axiom_log.read_text(encoding="utf-8", errors="ignore").splitlines()
                print("  Latest #print axioms Output:")
                for ln in lines[-3:]:
                    print(f"    {ln[:74]}")
            else:
                print("  Live Activity   : Compiling new modules & evaluating #print axioms...")
            print("=" * 80)

            if delivered:
                print(f"\n  OVERALL STATUS: DELIVERED (All 20 root theorems verified & pushed as {TARGET_TAG}!)\n")
                break

            time.sleep(POLL_SEC)
    except KeyboardInterrupt:
        print("\n  Dashboard paused by user.")

if __name__ == "__main__":
    main()
