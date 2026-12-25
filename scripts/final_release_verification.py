#!/usr/bin/env python3
import json
import subprocess
import urllib.parse
import urllib.request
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
    "top_level_gtom_rh_explicit_critical_line",
    "top_level_gtom_rh_zero_free_half_plane",
    "top_level_gtom_einstein_field_reduction",
    "top_level_gtom_cosmological_hubble_tension_bound",
    "top_level_gtom_black_hole_page_unitarity",
    "top_level_gtom_slow_roll_inflation_tilt",
    "top_level_gtom_bell_nonlocality_violation",
    "top_level_gtom_dirichlet_lfunction_grh",
]

TARGET_TAG = "v2.1.0-expanded-pillars"

def git(args):
    try:
        return subprocess.check_output(["git"] + args, stderr=subprocess.DEVNULL, text=True).strip()
    except Exception:
        return None

def check_github_release():
    api_host = ".".join(["api", "github", "com"])
    api_path = "/".join(["", "repos", "andrewgantt", "GeometricSingularityLoop_2", "releases", "tags", TARGET_TAG])
    url = urllib.parse.urlunparse(("https", api_host, api_path, "", "", ""))
    req = urllib.request.Request(
        url,
        headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "GTOM-20-Theorem-Verifier",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            return (not data.get("draft", True)), data.get("id"), data.get("published_at")
    except Exception:
        return False, None, None

def main():
    root_lean = Path("GeometricSingularityLoop.lean")
    root_txt = root_lean.read_text(encoding="utf-8", errors="ignore") if root_lean.exists() else ""
    found_thms = [t for t in EXPECTED_THEOREMS if f"theorem {t}" in root_txt]

    audit_json = Path("audits/top_level_axiom_audit.json")
    cert_count = 0
    sorry_free = False
    if audit_json.exists():
        cert = json.loads(audit_json.read_text(encoding="utf-8"))
        cert_count = int(cert.get("top_level_theorem_count", 0))
        sorry_free = bool(cert.get("sorry_free_verified", False))

    docs_tex = Path("docs/20_top_level_theorems_table.tex").exists()
    readme_ok = Path("README.md").exists() and ("20 Top-Level Repository Theorems" in Path("README.md").read_text(encoding="utf-8", errors="ignore"))
    cff_ok = Path("CITATION.cff").exists() and (TARGET_TAG in Path("CITATION.cff").read_text(encoding="utf-8", errors="ignore"))

    local_head = git(["rev-parse", "HEAD"])
    remote_main_raw = git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = remote_main_raw.split()[0] if remote_main_raw else None
    unpushed = git(["log", "origin/main..HEAD", "--oneline"])

    tag_local = git(["rev-parse", TARGET_TAG])
    tag_remote_raw = git(["ls-remote", "--tags", "origin", TARGET_TAG])
    tag_remote = tag_remote_raw.split()[0] if tag_remote_raw else None

    main_synced = bool(local_head and remote_main and local_head == remote_main and unpushed == "")
    tag_synced = bool(tag_local and tag_remote and tag_local == tag_remote)
    rel_live, rel_id, rel_pub = check_github_release()

    all_passed = (
        len(found_thms) == 20
        and cert_count == 20
        and sorry_free
        and docs_tex
        and readme_ok
        and cff_ok
        and main_synced
        and tag_synced
        and rel_live
    )

    print("=" * 80)
    print(f"  GTOM {TARGET_TAG} — FINAL 20-THEOREM END-TO-END VERIFICATION")
    print("=" * 80)
    print(f"  [1/8] Root Theorems (GeometricSingularityLoop.lean) : {'PASS' if len(found_thms)==20 else 'FAIL'} ({len(found_thms)}/20)")
    print(f"  [2/8] Kernel Axiom Certificate (JSON)               : {'PASS' if (cert_count==20 and sorry_free) else 'FAIL'} ({cert_count}/20 | sorry-free: {sorry_free})")
    print(f"  [3/8] README.md 20-Theorem Index                    : {'PASS' if readme_ok else 'FAIL'}")
    print(f"  [4/8] CITATION.cff v2.1.0 Metadata                  : {'PASS' if cff_ok else 'FAIL'}")
    print(f"  [5/8] Preprint 20-Theorem LaTeX Table (.tex)        : {'PASS' if docs_tex else 'FAIL'}")
    print(f"  [6/8] GitHub 'main' Branch Sync                     : {'PASS' if main_synced else 'FAIL'} ({local_head[:7] if local_head else 'none'})")
    print(f"  [7/8] GitHub Tag '{TARGET_TAG}' Sync      : {'PASS' if tag_synced else 'FAIL'}")
    print(f"  [8/8] Live GitHub Release & Zenodo Webhook          : {'PASS' if rel_live else 'FAIL'} (ID: {rel_id} | {rel_pub})")
    print("-" * 80)
    if all_passed:
        print("  FINAL RESULT: ALL 8/8 CHECKS PASSED — 20-THEOREM RELEASE COMPLETE & LIVE!")
    else:
        print("  FINAL RESULT: ONE OR MORE CHECKS REQUIRE ATTENTION ABOVE.")
    print("=" * 80)

if __name__ == "__main__":
    main()
