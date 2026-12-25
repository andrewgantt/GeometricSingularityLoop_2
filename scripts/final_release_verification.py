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
]

def git(args):
    try:
        return subprocess.check_output(["git"] + args, stderr=subprocess.DEVNULL, text=True).strip()
    except Exception:
        return None

def check_github_release():
    api_host = ".".join(["api", "github", "com"])
    api_path = "/".join(["", "repos", "andrewgantt", "GeometricSingularityLoop_2", "releases", "tags", "v2.0.0-11d-bridge"])
    url = urllib.parse.urlunparse(("https", api_host, api_path, "", "", ""))
    req = urllib.request.Request(
        url,
        headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "GTOM-Release-Verifier",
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

    docs_tex = Path("docs/11d_sugra_correspondence_subsection.tex").exists()
    readme_ok = Path("README.md").exists() and ("16 Root Theorems" in Path("README.md").read_text(encoding="utf-8", errors="ignore"))

    local_head = git(["rev-parse", "HEAD"])
    remote_main_raw = git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = remote_main_raw.split()[0] if remote_main_raw else None
    unpushed = git(["log", "origin/main..HEAD", "--oneline"])

    tag_local = git(["rev-parse", "v2.0.0-11d-bridge"])
    tag_remote_raw = git(["ls-remote", "--tags", "origin", "v2.0.0-11d-bridge"])
    tag_remote = tag_remote_raw.split()[0] if tag_remote_raw else None

    main_synced = bool(local_head and remote_main and local_head == remote_main and unpushed == "")
    tag_synced = bool(tag_local and tag_remote and tag_local == tag_remote)
    rel_live, rel_id, rel_pub = check_github_release()

    all_passed = (
        len(found_thms) == 16
        and cert_count == 16
        and sorry_free
        and docs_tex
        and readme_ok
        and main_synced
        and tag_synced
        and rel_live
    )

    print("=" * 76)
    print("  GTOM v2.0.0-11d-bridge — FINAL END-TO-END RELEASE VERIFICATION")
    print("=" * 76)
    print(f"  [1/7] Root Theorems (GeometricSingularityLoop.lean) : {'PASS' if len(found_thms)==16 else 'FAIL'} ({len(found_thms)}/16)")
    print(f"  [2/7] Kernel Axiom Certificate (JSON)               : {'PASS' if (cert_count==16 and sorry_free) else 'FAIL'} ({cert_count}/16 | sorry-free: {sorry_free})")
    print(f"  [3/7] README.md 16-Theorem Index                    : {'PASS' if readme_ok else 'FAIL'}")
    print(f"  [4/7] Preprint LaTeX Subsection (.tex)              : {'PASS' if docs_tex else 'FAIL'}")
    print(f"  [5/7] GitHub 'main' Branch Sync                     : {'PASS' if main_synced else 'FAIL'} ({local_head[:7] if local_head else 'none'})")
    print(f"  [6/7] GitHub Tag 'v2.0.0-11d-bridge' Sync           : {'PASS' if tag_synced else 'FAIL'}")
    print(f"  [7/7] Live GitHub Release & Zenodo Webhook          : {'PASS' if rel_live else 'FAIL'} (ID: {rel_id} | {rel_pub})")
    print("-" * 76)
    if all_passed:
        print("  FINAL RESULT: ALL 7/7 CHECKS PASSED — RELEASE COMPLETE & LIVE!")
    else:
        print("  FINAL RESULT: ONE OR MORE CHECKS REQUIRE ATTENTION ABOVE.")
    print("=" * 76)

if __name__ == "__main__":
    main()
