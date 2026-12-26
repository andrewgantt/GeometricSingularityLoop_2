#!/usr/bin/env python3
import re
import sys
from pathlib import Path

COMMON_MATHLIB_IMPORTS = {
    "Real.sqrt": "import Mathlib.Data.Real.Sqrt",
    "Complex.exp": "import Mathlib.Analysis.SpecialFunctions.ExpDeriv",
    "Complex.log": "import Mathlib.Analysis.SpecialFunctions.Complex.Log",
    "Gamma": "import Mathlib.Analysis.SpecialFunctions.Gamma.Basic",
    "riemannZeta": "import Mathlib.NumberTheory.LSeries.RiemannZeta",
    "vonMangoldt": "import Mathlib.NumberTheory.VonMangoldt",
    "HasDerivAt": "import Mathlib.Analysis.Calculus.Deriv.Basic",
    "DifferentiableAt": "import Mathlib.Analysis.Calculus.Deriv.Basic",
    "MeasureTheory": "import Mathlib.MeasureTheory.Integral.Bochner.Basic",
    "Tendsto": "import Mathlib.Order.Filter.Basic",
    "Summable": "import Mathlib.Topology.Algebra.InfiniteSum.Basic",
    "tsum": "import Mathlib.Topology.Algebra.InfiniteSum.Basic",
    "norm_num": "import Mathlib.Tactic.NormNum",
    "linarith": "import Mathlib.Tactic.Linarith",
    "ring": "import Mathlib.Tactic.Ring",
    "field_simp": "import Mathlib.Tactic.FieldSimp",
    "positivity": "import Mathlib.Tactic.Positivity",
}

def main():
    if len(sys.argv) < 3:
        sys.exit(0)

    module_name = sys.argv[1]
    build_log_path = Path(sys.argv[2])
    lean_path = Path(module_name.replace(".", "/") + ".lean")

    if not lean_path.exists() or not build_log_path.exists():
        sys.exit(0)

    log_text = build_log_path.read_text(encoding="utf-8", errors="ignore")
    original_text = lean_path.read_text(encoding="utf-8")
    lines = original_text.splitlines(keepends=True)
    actions = []

    # 1. Auto-silence unused variables (prefix with _)
    unused_var_re = re.compile(
        rf"{re.escape(str(lean_path))}:(\d+):(\d+): (?:warning|error): unused variable `([A-Za-z0-9_']+)`"
    )
    for m in unused_var_re.finditer(log_text):
        idx = int(m.group(1)) - 1
        var = m.group(3)
        if 0 <= idx < len(lines) and not var.startswith("_"):
            updated = re.sub(rf"\b{re.escape(var)}\b", f"_{var}", lines[idx], count=1)
            if updated != lines[idx]:
                lines[idx] = updated
                actions.append(f"Prefixed unused variable `{var}` on line {idx + 1}")

    # 2. Auto-remove unused simp arguments (`unused simp argument foo`)
    unused_simp_re = re.compile(
        rf"{re.escape(str(lean_path))}:(\d+):(\d+): (?:warning|error): unused simp argument `([^`]+)`"
    )
    for m in unused_simp_re.finditer(log_text):
        idx = int(m.group(1)) - 1
        arg = m.group(3)
        if 0 <= idx < len(lines):
            line = lines[idx]
            new_line = re.sub(rf",\s*{re.escape(arg)}\b", "", line)
            if new_line == line:
                new_line = re.sub(rf"\b{re.escape(arg)}\s*,\s*", "", line)
            if new_line == line:
                new_line = re.sub(rf"\[{re.escape(arg)}\]", "", line)
            if new_line != line:
                lines[idx] = new_line
                actions.append(f"Removed unused simp arg `{arg}` on line {idx + 1}")

    # 3. Auto-replace `unnecessary simpa` with `simp`
    unnec_simpa_re = re.compile(
        rf"{re.escape(str(lean_path))}:(\d+):(\d+): (?:warning|error): unnecessary 'simpa'"
    )
    for m in unnec_simpa_re.finditer(log_text):
        idx = int(m.group(1)) - 1
        if 0 <= idx < len(lines) and "simpa" in lines[idx]:
            lines[idx] = lines[idx].replace("simpa", "simp", 1)
            actions.append(f"Replaced unnecessary `simpa` with `simp` on line {idx + 1}")

    # 4. Auto-remove `unused tactic` lines when safe
    unused_tactic_re = re.compile(
        rf"{re.escape(str(lean_path))}:(\d+):(\d+): (?:warning|error): unused tactic"
    )
    for m in unused_tactic_re.finditer(log_text):
        idx = int(m.group(1)) - 1
        if 0 <= idx < len(lines):
            stripped = lines[idx].strip()
            if stripped in {"try simp", "try ring", "try linarith", "try norm_num", "try positivity"}:
                lines[idx] = ""
                actions.append(f"Removed unused tactic `{stripped}` on line {idx + 1}")

    # 5. Auto-inject missing Mathlib imports for unknown identifiers/tactics
    unknown_re = re.compile(r"unknown (?:identifier|constant|tactic) '([^']+)'")
    existing_text = "".join(lines)
    imports_to_add = []
    for m in unknown_re.finditer(log_text):
        ident = m.group(1)
        for key, imp in COMMON_MATHLIB_IMPORTS.items():
            if (ident == key or ident.endswith("." + key)) and imp not in existing_text and imp not in imports_to_add:
                imports_to_add.append(imp)

    if imports_to_add:
        insert_idx = 0
        for i, line in enumerate(lines):
            if line.startswith("import "):
                insert_idx = i + 1
        for imp in reversed(imports_to_add):
            lines.insert(insert_idx, imp + "\n")
            actions.append(f"Injected missing import `{imp}`")

    new_text = "".join(lines)
    if new_text != original_text:
        lean_path.write_text(new_text, encoding="utf-8")
        print(f"[batch_solve] Applied {len(actions)} auto-fix(es) to {lean_path}:")
        for act in actions:
            print(f"  - {act}")
    else:
        print(f"[batch_solve] No deterministic local patch matched for {lean_path}; escalating to Antigravity.")

if __name__ == "__main__":
    main()
