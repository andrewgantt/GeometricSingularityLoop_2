#!/usr/bin/env python3
import json
import os
import subprocess
import time
from datetime import datetime, timedelta
from pathlib import Path

SAMPLE_SEC = 3.0
TARGET_THEOREMS = 20
TARGET_TAG = "v2.1.0-expanded-pillars"

V210_TARGETS = [
    ".lake/build/lib/lean/GeometricSingularityLoop/BlackHoleHawkingPageLoop.olean",
    ".lake/build/lib/lean/GeometricSingularityLoop/CosmologicalInflationSlowRoll.olean",
    ".lake/build/lib/lean/GeometricSingularityLoop/QuantumEntanglementBellNonlocality.olean",
    ".lake/build/lib/lean/GeometricSingularityLoop/DirichletLFunctionGRHBridge.olean",
    ".lake/build/lib/lean/GeometricSingularityLoop.olean",
]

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

def get_process_table():
    try:
        out = subprocess.check_output(
            ["ps", "-axo", "pid,pcpu,pmem,etime,comm"], text=True
        )
        rows = []
        for line in out.splitlines()[1:]:
            parts = line.split(None, 4)
            if len(parts) == 5:
                base = os.path.basename(parts[4]).lower()
                if base in ("lean", "lake", "git", "leanchecker"):
                    rows.append({
                        "pid": parts[0],
                        "cpu": float(parts[1]),
                        "mem": float(parts[2]),
                        "etime": parts[3],
                        "cmd": base,
                    })
        return rows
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

def find_lock_files(repo: Path):
    locks = []
    git_lock = repo / ".git" / "index.lock"
    if git_lock.exists():
        locks.append(str(git_lock))
    lake_dir = repo / ".lake"
    if lake_dir.exists():
        locks.extend(str(p) for p in lake_dir.rglob("*.lock"))
    return locks

def check_git_synced() -> bool:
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
    lake_build = repo / ".lake" / "build"
    audit_json = repo / "audits" / "top_level_axiom_audit.json"

    print(f"Sampling live compiler & disk telemetry for {SAMPLE_SEC:.1f}s...")
    t0 = time.time()
    n0 = count_oleans(lake_build)
    time.sleep(SAMPLE_SEC)
    dt = max(time.time() - t0, 1e-6)
    n1 = count_oleans(lake_build)

    built_v210 = [t for t in V210_TARGETS if (repo / t).exists()]
    procs = get_process_table()
    lean_procs = [p for p in procs if p["cmd"] in ("lean", "leanchecker")]
    lake_procs = [p for p in procs if p["cmd"] == "lake"]
    git_procs = [p for p in procs if p["cmd"] == "git"]
    locks = find_lock_files(repo)

    total_lean_cpu = sum(p["cpu"] for p in lean_procs)
    total_lake_cpu = sum(p["cpu"] for p in lake_procs)
    olean_rate = max((n1 - n0) / dt, 0.0)

    cert_20 = False
    sorry_free = False
    if audit_json.exists():
        try:
            d = json.loads(audit_json.read_text(encoding="utf-8"))
            cert_20 = int(d.get("top_level_theorem_count", 0)) >= TARGET_THEOREMS
            sorry_free = bool(d.get("sorry_free_verified", False))
        except Exception:
            pass

    git_synced = check_git_synced() if cert_20 else False

    if cert_20 and sorry_free and git_synced:
        status_label = "DELIVERED — All 20 Root Theorems Verified & Pushed"
        detail_note = f"Certificate 20/20 sorry-free & tag {TARGET_TAG} synced."
        eta_best = eta_exp = eta_cons = 0.0
    elif cert_20 and sorry_free:
        status_label = "STAGE 3/3 — Pushing Commit & Tag to GitHub"
        detail_note = "20-theorem audit passed; syncing main and tag with origin."
        eta_best, eta_exp, eta_cons = 3.0, 7.0, 15.0
    elif locks:
        status_label = "BLOCKED BY LOCK — Stale Lock File Detected"
        detail_note = f"Found {len(locks)} lock file(s); remove before running audit."
        eta_best, eta_exp, eta_cons = 15.0, 25.0, 45.0
    elif total_lean_cpu > 10.0:
        rem_targets = max(len(V210_TARGETS) - len(built_v210), 0)
        status_label = f"ACTIVE — Direct Lean Kernel Checking ({len(built_v210)}/5 targets built)"
        detail_note = f"'lean' worker active at {total_lean_cpu:.1f}% CPU; {rem_targets} target(s) remaining."
        eta_exp = (rem_targets * 5.0) + 12.0
        eta_best = eta_exp * 0.65
        eta_cons = eta_exp * 1.60
    elif (len(lean_procs) + len(lake_procs)) > 0 and (total_lean_cpu + total_lake_cpu) <= 1.0:
        status_label = "IDLE ZOMBIE WORKERS — 0.0% CPU (Needs Restart)"
        detail_note = "Stale lean/lake processes sitting at 0.0% CPU; kill & re-run audit."
        eta_best, eta_exp, eta_cons = 15.0, 25.0, 45.0
    else:
        status_label = "READY / CLEAN — Ready for Direct Lean Audit"
        detail_note = f"{len(built_v210)}/5 v2.1.0 targets built; zero stale workers."
        eta_best, eta_exp, eta_cons = 15.0, 25.0, 45.0

    now = datetime.now()
    print("\n" + "=" * 78)
    print("  GTOM v2.1.0 — REAL-TIME ETA ANALYSIS & BOTTLENECK DIAGNOSTIC")
    print("=" * 78)
    print(f"  Local Time (Barnstable, MA) : {now.strftime('%I:%M:%S %p EST')}")
    print(f"  Pipeline Status             : {status_label}")
    print(f"  Diagnostic Detail           : {detail_note}")
    print("-" * 78)
    print(f"  v2.1.0 Compiled Targets     : {len(built_v210)} / {len(V210_TARGETS)} new .olean files")
    print(f"  Total Cached .olean Modules : {n1:,}  (Delta: +{n1 - n0} in {dt:.1f}s | {olean_rate:.2f} mod/s)")
    print(f"  Active Worker CPU           : {total_lean_cpu:.1f}% lean  ({len(lean_procs)} lean, {len(lake_procs)} lake, {len(git_procs)} git)")
    print(f"  Stale Lock Files            : {len(locks)}")
    if procs:
        print("-" * 78)
        print(f"  {'PID':<8} {'CPU%':<8} {'MEM%':<8} {'RUNTIME':<12} {'PROCESS'}")
        for p in procs[:6]:
            print(f"  {p['pid']:<8} {p['cpu']:<8.1f} {p['mem']:<8.1f} {p['etime']:<12} {p['cmd']}")
    print("-" * 78)
    print(f"  Best-Case Delivery ETA      : {fmt_dur(eta_best):<14} -> {(now + timedelta(seconds=eta_best)).strftime('%I:%M:%S %p')}")
    print(f"  Expected Delivery ETA       : {fmt_dur(eta_exp):<14} -> {(now + timedelta(seconds=eta_exp)).strftime('%I:%M:%S %p')}")
    print(f"  Conservative Delivery ETA   : {fmt_dur(eta_cons):<14} -> {(now + timedelta(seconds=eta_cons)).strftime('%I:%M:%S %p')}")
    print("=" * 78 + "\n")

if __name__ == "__main__":
    main()
