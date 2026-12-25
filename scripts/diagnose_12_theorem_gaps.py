#!/usr/bin/env python3
import json
import subprocess
from pathlib import Path

EXPECTED = [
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

def sh(cmd):
    try:
        return subprocess.check_output(cmd, stderr=subprocess.STDOUT, text=True).strip()
    except subprocess.CalledProcessError as e:
        return f"ERR: {e.output.strip()}"

root_lean = Path("GeometricSingularityLoop.lean")
txt = root_lean.read_text(encoding="utf-8", errors="ignore") if root_lean.exists() else ""
missing_thms = [t for t in EXPECTED if f"theorem {t}" not in txt]

print("================ 12-THEOREM DIAGNOSTIC SNAPSHOT ================")
print(f"1. Missing in GeometricSingularityLoop.lean ({len(missing_thms)}):")
for m in missing_thms:
    print(f"   - {m}")

print("\n2. Axiom Audit Status:")
audit_json = Path("audits/top_level_axiom_audit.json")
axiom_raw = Path("audits/axiom_check_raw.txt")
if audit_json.exists():
    d = json.loads(audit_json.read_text(encoding="utf-8"))
    print(f"   JSON count={d.get('top_level_theorem_count')} | sorry_free={d.get('sorry_free_verified')} | time={d.get('timestamp')}")
else:
    print("   JSON file missing.")
if axiom_raw.exists():
    lines = axiom_raw.read_text(encoding="utf-8", errors="ignore").splitlines()
    print(f"   Raw axiom log ({len(lines)} lines) tail:")
    for ln in lines[-6:]:
        print(f"     {ln[:72]}")
else:
    print("   Raw axiom log missing.")

print("\n3. Git Remote, Status & Unpushed Commits:")
print(f"   Remote origin : {sh(['git', 'remote', 'get-url', 'origin'])}")
print(f"   Local HEAD    : {sh(['git', 'rev-parse', '--short', 'HEAD'])}")
print(f"   Remote main   : {sh(['git', 'ls-remote', 'origin', 'refs/heads/main'])}")
print(f"   Unpushed log  : {sh(['git', 'log', 'origin/main..HEAD', '--oneline']) or '(none)'}")
print(f"   Dirty files   :\n{sh(['git', 'status', '-s']) or '   (clean)'}")
print("================================================================")
