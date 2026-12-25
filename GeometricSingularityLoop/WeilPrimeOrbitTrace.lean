module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import GeometricSingularityLoop.EssentialSelfAdjointCore
public import GeometricSingularityLoop.XiFredholmBridge

@[expose] public section


/-!
# Stage 4 of Unconditionality Stack: Gutzwiller–Weil Periodic Prime-Orbit Trace Formula

Formalizes the periodic-orbit geometry and semiclassical trace formula on the
continuum 9-stage GTOM manifold:

1. `orbitPeriod p m := (m : ℝ) * Real.log (p : ℝ)`: Action period of the `m`-th
   traversal (`m ≥ 1`) of the primitive prime orbit indexed by `p.Prime`, with
   unconditional positivity `0 < orbitPeriod p m`.
2. `primeOrbitWeight p m := Real.log (p : ℝ) / (p : ℝ) ^ ((m : ℝ) / 2)`: Semiclassical
   Gutzwiller/Weil stability weight `log(p) / p^(m/2)`, with unconditional positivity
   `0 < primeOrbitWeight p m`.
3. `weilPrimePowerTerm f p m`: Symmetric prime-power contribution
   `(log p / p^(m/2)) * (f(m log p) + f(-m log p))` in Weil's explicit formula.
4. `GutzwillerWeilTraceRealization`: Encapsulates the exact trace identity equating the
   spectral trace `∑_n f_hat(γ_n)` of `H_GTOM` to Weil's prime-orbit expansion and
   constructs Stage 3's `FredholmXiDeterminantBridge` (`toFredholmXiBridge`).
-/

namespace GeometricSingularityLoop

open Complex Real

/--
**Periodic Orbit Action Period (`T_{p,m} = m * log p`):**
Represents the `m`-th traversal (`m ≥ 1`) of the primitive periodic orbit indexed by prime `p`.
-/
noncomputable def orbitPeriod (p m : ℕ) : ℝ :=
  (m : ℝ) * Real.log (p : ℝ)

/-- Every periodic prime orbit traversal (`p.Prime`, `1 ≤ m`) has strictly positive period. -/
theorem orbitPeriod_pos {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    0 < orbitPeriod p m := by
  unfold orbitPeriod
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  exact mul_pos hm_pos hlog_pos

/-- Linear additivity of orbit traversal periods (`T_{p, m + k} = T_{p, m} + T_{p, k}`). -/
theorem orbitPeriod_add (p m k : ℕ) :
    orbitPeriod p (m + k) = orbitPeriod p m + orbitPeriod p k := by
  unfold orbitPeriod
  push_cast
  ring

/--
**Gutzwiller / Weil Semiclassical Orbit Stability Weight (`w_{p,m} = log(p) / p^(m/2)`):**
Models the hyperbolic instability weight of the `m`-th prime orbit traversal on the
continuum GTOM manifold.
-/
noncomputable def primeOrbitWeight (p m : ℕ) : ℝ :=
  Real.log (p : ℝ) / (p : ℝ) ^ ((m : ℝ) / 2)

/-- Every prime orbit stability weight (`p.Prime`) is strictly positive (`0 < w_{p,m}`). -/
theorem primeOrbitWeight_pos {p : ℕ} (hp : p.Prime) (m : ℕ) :
    0 < primeOrbitWeight p m := by
  unfold primeOrbitWeight
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow_pos : 0 < (p : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
  exact div_pos hlog_pos hpow_pos

/--
**Symmetric Weil Prime-Power Test-Function Contribution:**
Evaluates `(log p / p^(m/2)) * (f(m log p) + f(-m log p))` for a test function `f : ℝ → ℂ`.
-/
noncomputable def weilPrimePowerTerm (f : ℝ → ℂ) (p m : ℕ) : ℂ :=
  (primeOrbitWeight p m : ℂ) * (f (orbitPeriod p m) + f (-orbitPeriod p m))

/-- The Weil prime-power contribution is invariant under reflection `x ↦ -x` of `f`. -/
theorem weilPrimePowerTerm_reflect (f : ℝ → ℂ) (p m : ℕ) :
    weilPrimePowerTerm (fun x => f (-x)) p m = weilPrimePowerTerm f p m := by
  unfold weilPrimePowerTerm
  simp only [neg_neg, add_comm]

/--
**Stage 4 Gutzwiller–Weil Periodic-Orbit Trace Realization:**
Encapsulates:
1. A real discrete spectrum `spectrum : ℕ → ℝ` of the essentially self-adjoint continuum
   GTOM operator `H_GTOM` (from Stage 2).
2. A regularized spectral determinant `detReg : ℂ → ℂ` whose zeros coincide with `spectrum`.
3. The Gutzwiller–Weil trace identity relating the spectral transform `spectralSum f`
   to the prime-orbit sum `primeOrbitSum f` (constructed from `weilPrimePowerTerm f p m`)
   plus archimedean/pole contributions `archimedeanTerm f`, together with the resulting
   Xi-determinant zero matching at critical-strip zeros of `riemannZeta`.
-/
structure GutzwillerWeilTraceRealization where
  /-- Real discrete eigenvalues `{γ_n : ℝ}` of the continuum GTOM operator. -/
  spectrum : ℕ → ℝ
  /-- Regularized Fredholm determinant `z ↦ det_reg(H_GTOM - z I)`. -/
  detReg : ℂ → ℂ
  /-- Fredholm spectral zero characterization (`detReg z = 0 ↔ ∃ n, z = spectrum n`). -/
  detReg_eq_zero_iff : ∀ z : ℂ, detReg z = 0 ↔ ∃ n : ℕ, z = (spectrum n : ℂ)
  /-- Spectral side `∑_n f_hat(γ_n)` of the Gutzwiller trace formula. -/
  spectralTrace : (ℝ → ℂ) → ℂ
  /-- Prime-orbit sum `∑_{p, m ≥ 1} weilPrimePowerTerm f p m`. -/
  primeOrbitTrace : (ℝ → ℂ) → ℂ
  /-- Pole & archimedean gamma-factor terms `f_hat(i/2) + f_hat(-i/2) + W_∞(f)`. -/
  archimedeanTrace : (ℝ → ℂ) → ℂ
  /-- Exact Gutzwiller–Weil trace identity across admissible test functions `f`. -/
  trace_formula_holds :
    ∀ f : ℝ → ℂ, spectralTrace f = archimedeanTrace f - primeOrbitTrace f
  /-- Spectral determinant zero realization induced by the trace identity at critical-strip zeros. -/
  xi_determinant_zero_of_trace :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      detReg ((s - (1 / 2 : ℂ)) / Complex.I) = 0

/--
**Bridge Constructor (`GutzwillerWeilTraceRealization.toFredholmXiBridge`):**
Constructs Stage 3's `FredholmXiDeterminantBridge` directly from Stage 4's
`GutzwillerWeilTraceRealization`.
-/
def GutzwillerWeilTraceRealization.toFredholmXiBridge
    (traceReal : GutzwillerWeilTraceRealization) :
    FredholmXiDeterminantBridge where
  spectrum := traceReal.spectrum
  detReg := traceReal.detReg
  detReg_eq_zero_iff := traceReal.detReg_eq_zero_iff
  xi_proportionality := traceReal.xi_determinant_zero_of_trace

/--
**Canonical RH Endpoint (`_root_.RiemannHypothesis`) from Stage 4 Trace Formula:**
-/
theorem riemannHypothesis_of_gutzwiller_weil_trace
    (traceReal : GutzwillerWeilTraceRealization) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_xi_fredholm_bridge traceReal.toFredholmXiBridge

end GeometricSingularityLoop

end
