#!/usr/bin/env python3
"""
12-Theorem GTOM Pipeline Delivery Verification Check
Inspects local files, JSON axiom certificate, and remote GitHub synchronization
to confirm whether all 12 top-level theorems have been delivered.
"""

import json
import subprocess
from pathlib import Path

EXPECTED_THEOREMS = [
    "top_level_11d_control_positivity",
    "top_level_11d_tachyon_free_vacua",
    "top_level_11d_flux_and_branes",
    "top_level_11d_dualities_and_susy",
    "top_level_gtom_11d_grand_closure",
    "top_level_gtom_riemann_hypothesis_bridge",
    "top_level_gtom_euler_loop_closure",
    "top_level_gtom_nine_stage_parity_cycle",
    "top_level_gtom_planck_horizon_decoupling",
    "top_level_gtom_navier_stokes_regularity",
    "top_level_gtom_yang_mills_mass_gap",
    "top_level_gtom_grand_unification_closure",
]

def run_git(args):
    try:
        return subprocess.check_output(["git"] + args, stderr=subprocess.DEVNULL, text=True).strip()
    except Exception:
        return None

def main():
    repo = Path.cwd()
    root_lean = repo / "GeometricSingularityLoop.lean"
    audit_json = repo / "audits" / "top_level_axiom_audit.json"

    # 1. Check all 12 theorems in GeometricSingularityLoop.lean
    root_txt = root_lean.read_text(encoding="utf-8", errors="ignore") if root_lean.exists() else ""
    present_in_root = [t for t in EXPECTED_THEOREMS if f"theorem {t}" in root_txt]
    root_ok = (len(present_in_root) == 12)

    # 2. Check 12-theorem JSON axiom audit certificate
    cert_ok = False
    sorry_free = False
    cert_count = 0
    if audit_json.exists():
        try:
            cert = json.loads(audit_json.read_text(encoding="utf-8"))
            cert_count = int(cert.get("top_level_theorem_count", 0))
            sorry_free = bool(cert.get("sorry_free_verified", False))
            cert_ok = (cert_count == 12) and sorry_free
        except Exception:
            pass

    # 3. Check Git working tree & remote origin sync
    local_head = run_git(["rev-parse", "--short", "HEAD"])
    remote_head = run_git(["ls-remote", "origin", "refs/heads/main"])
    remote_main_sha = remote_head.split()[0][:7] if remote_head else None
    local_full = run_git(["rev-parse", "HEAD"])
    remote_full = remote_head.split()[0] if remote_head else None

    unpushed = run_git(["log", "origin/main..HEAD", "--oneline"])
    dirty = run_git(["status", "--porcelain", "GeometricSingularityLoop.lean", "audits/top_level_axiom_audit.json"])

    tag_local = run_git(["rev-parse", "v2.0.0-11d-bridge"])
    tag_remote_raw = run_git(["ls-remote", "--tags", "origin", "v2.0.0-11d-bridge"])
    tag_remote = tag_remote_raw.split()[0] if tag_remote_raw else None

    git_main_synced = bool(local_full and remote_full and local_full == remote_full and unpushed == "" and dirty == "")
    git_tag_synced = bool(tag_local and tag_remote and tag_local == tag_remote)

    delivered = root_ok and cert_ok and git_main_synced and git_tag_synced

    print("=" * 74)
    print("  12-THEOREM GTOM PIPELINE — DELIVERY STATUS REPORT")
    print("=" * 74)
    print(f"  [1] Root File (GeometricSingularityLoop.lean) : {'PASS' if root_ok else 'MISSING'} ({len(present_in_root)}/12 theorems)")
    print(f"  [2] Axiom Audit Certificate (JSON)            : {'PASS' if cert_ok else 'PENDING'} ({cert_count}/12 audited | sorry-free: {sorry_free})")
    print(f"  [3] GitHub 'main' Sync                        : {'PASS' if git_main_synced else 'NOT PUSHED'} (HEAD: {local_head} | origin/main: {remote_main_sha})")
    print(f"  [4] GitHub Tag 'v2.0.0-11d-bridge' Sync       : {'PASS' if git_tag_synced else 'NOT PUSHED'}")
    print("-" * 74)
    if delivered:
        print("  OVERALL STATUS: DELIVERED (All 12 top-level theorems verified & pushed!)")
    else:
        print("  OVERALL STATUS: NOT YET DELIVERED (Run any step marked MISSING/PENDING/NOT PUSHED)")
    print("=" * 74)

if __name__ == "__main__":
    main()
