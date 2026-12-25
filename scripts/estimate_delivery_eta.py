#!/usr/bin/env python3
"""
Dynamic Delivery ETA Estimator for the 12-Theorem GTOM Pipeline
Samples real-time .olean throughput, CPU activity, and pipeline stage states
to compute Best-Case, Expected, and Conservative delivery ETAs.
"""

import json
import os
import subprocess
import time
from datetime import datetime, timedelta
from pathlib import Path

SAMPLE_WINDOW_SEC = 3.0
TARGET_OLEANS = 343_138
TARGET_THEOREMS = 12

def fmt_duration(sec: float) -> str:
    if sec <= 0:
        return "0s"
    m, s = divmod(int(round(sec)), 60)
    h, m = divmod(m, 60)
    if h > 0:
        return f"{h}h {m:02d}m {s:02d}s"
    if m > 0:
        return f"{m}m {s:02d}s"
    return f"{s}s"

def count_oleans(root: Path) -> int:
    if not root.exists():
        return 0
    total = 0
    for _, _, files in os.walk(root):
        for f in files:
            if f.endswith(".olean"):
                total += 1
    return total

def active_lean_cpu() -> float:
    try:
        out = subprocess.check_output(["ps", "-axo", "pcpu,comm"], text=True)
        cpu_sum = 0.0
        for line in out.splitlines()[1:]:
            parts = line.split(None, 1)
            if len(parts) == 2 and any(k in parts[1].lower() for k in ("lean", "lake", "git")):
                cpu_sum += float(parts[0])
        return cpu_sum
    except Exception:
        return 0.0

def check_git_synced() -> bool:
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

def main() -> None:
    repo = Path.cwd()
    lake_build = repo / ".lake" / "build"
    root_lean = repo / "GeometricSingularityLoop.lean"
    axiom_log = repo / "audits" / "axiom_check_raw.txt"
    audit_json = repo / "audits" / "top_level_axiom_audit.json"

    print(f"Sampling live system telemetry for {SAMPLE_WINDOW_SEC:.1f}s...")
    t0 = time.time()
    n0 = count_oleans(lake_build)
    time.sleep(SAMPLE_WINDOW_SEC)
    dt = max(time.time() - t0, 1e-6)
    n1 = count_oleans(lake_build)
    cpu_load = active_lean_cpu()

    olean_rate = max((n1 - n0) / dt, 0.0)

    # Check milestone states
    has_12_in_root = root_lean.exists() and (
        "top_level_gtom_grand_unification_closure" in root_lean.read_text(encoding="utf-8", errors="ignore")
    )
    cert_12_done = False
    if audit_json.exists():
        try:
            cert = json.loads(audit_json.read_text(encoding="utf-8"))
            cert_12_done = int(cert.get("top_level_theorem_count", 0)) >= TARGET_THEOREMS
        except Exception:
            cert_12_done = False

    git_synced = check_git_synced() if cert_12_done else False

    # Estimate remaining seconds by active stage
    if cert_12_done and git_synced:
        est_expected = 0.0
        stage_label = "ALL DELIVERABLES DELIVERED & PUSHED"
    elif cert_12_done:
        est_expected = 6.0
        stage_label = "Stage 4/4: Git Commit & Tag Push to GitHub"
    elif not has_12_in_root:
        est_expected = 48.0
        stage_label = "Stage 0/4: Writing Theorems 7-12 + Full Axiom Audit"
    else:
        rem_oleans = max(TARGET_OLEANS - n1, 0)
        if rem_oleans > 0 and olean_rate > 1.0:
            compile_sec = rem_oleans / olean_rate
            est_expected = compile_sec + 35.0
            stage_label = f"Stage 1/4: Compiling Remaining {rem_oleans:,} .olean Modules"
        elif cpu_load > 10.0:
            # All 343k .olean modules cached; Lean kernel is actively checking #print axioms / leanchecker
            est_expected = 25.0
            stage_label = "Stage 1-2/4: In-Memory Kernel Axiom Check & Replay"
        else:
            est_expected = 35.0
            stage_label = "Stage 1/4: Ready / Queued for Audit Execution"

    est_best = est_expected * 0.70
    est_conservative = est_expected * 1.45
    now = datetime.now()

    print("\n" + "=" * 74)
    print("  GTOM 12-THEOREM PIPELINE — DELIVERY ETA ESTIMATION REPORT")
    print("=" * 74)
    print(f"  Current Local Time  : {now.strftime('%I:%M:%S %p %Z')}")
    print(f"  Active Pipeline Step: {stage_label}")
    print(f"  Cached .olean Count : {n1:,} / {TARGET_OLEANS:,} ({min(100.0, n1 / TARGET_OLEANS * 100):.2f}%)")
    print(f"  Live Build Velocity : {olean_rate:,.1f} modules/sec  |  Worker CPU: {cpu_load:.1f}%")
    print("-" * 74)
    print(f"  Best-Case ETA       : {fmt_duration(est_best):<14} -> {(now + timedelta(seconds=est_best)).strftime('%I:%M:%S %p')}")
    print(f"  Expected ETA        : {fmt_duration(est_expected):<14} -> {(now + timedelta(seconds=est_expected)).strftime('%I:%M:%S %p')}")
    print(f"  Conservative ETA    : {fmt_duration(est_conservative):<14} -> {(now + timedelta(seconds=est_conservative)).strftime('%I:%M:%S %p')}")
    print("=" * 74 + "\n")

if __name__ == "__main__":
    main()
