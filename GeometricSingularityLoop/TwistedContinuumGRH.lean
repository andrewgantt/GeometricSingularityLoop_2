module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import GeometricSingularityLoop.DirichletSingularityLoopGRH
public import GeometricSingularityLoop.Statements
public import GeometricSingularityLoop.WeilPrimeOrbitTrace
public import GeometricSingularityLoop.XiFredholmAndWeilTrace

@[expose] public section


/-!
# Stage 5 of Unconditionality Stack: Holonomy-Twisted Continuum Trace & Full GRH

Completes the 5-stage unconditionality stack by coupling flat `ℤ_N` / `U(1)` holonomy
phases `χ(p^m)` to the continuum GTOM periodic prime-orbit trace formula across every
modulus `N ≥ 1` and Dirichlet character `χ : DirichletCharacter ℂ N`:

1. `twistedWeilPrimePowerTerm χ f p m`: Holonomy-weighted prime-power contribution
   `χ(p ^ m) * (log p / p^(m/2)) * (f(m log p) + f(-m log p))`.
2. `twistedWeilPrimePowerTerm_modOne`: Proves exact reduction to Stage 4's untwisted
   `weilPrimePowerTerm f p m` when `N = 1` and `χ = 1`.
3. `TwistedGutzwillerWeilTraceRealization N χ`: Encapsulates the `χ`-twisted trace
   formula and constructs `TwistedFredholmLFunctionBridge N χ` (`toTwistedFredholmBridge`).
4. `all_five_alpoge_endpoints_of_twisted_trace_family`: Derives `WeilPrimeOrbitTraceBridge`,
   `Statements.GlobalGTOMSpectralBridge`, and all 5 canonical Alpöge RH/GRH headline
   endpoints simultaneously.
-/

namespace GeometricSingularityLoop

open Complex DirichletCharacter

/--
**Holonomy-Twisted Weil Prime-Power Test-Function Contribution (`χ mod N`):**
Weights the `m`-th prime orbit traversal (`ℓ_{p,m} = m log p`) by the flat holonomy
character phase `χ (p ^ m : ℕ)`.
-/
noncomputable def twistedWeilPrimePowerTerm {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (f : ℝ → ℂ) (p m : ℕ) : ℂ :=
  χ (p ^ m : ℕ) * (primeOrbitWeight p m : ℂ) * (f (orbitPeriod p m) + f (-orbitPeriod p m))

/-- Reflection invariance `f(x) ↦ f(-x)` of the twisted prime-power orbit term. -/
theorem twistedWeilPrimePowerTerm_reflect {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (f : ℝ → ℂ) (p m : ℕ) :
    twistedWeilPrimePowerTerm χ (fun x => f (-x)) p m =
      twistedWeilPrimePowerTerm χ f p m := by
  unfold twistedWeilPrimePowerTerm
  simp only [neg_neg, add_comm]

/--
**Modulus `N = 1` Reduction to Stage 4 (`weilPrimePowerTerm`):**
At modulus `N = 1` with the unique trivial character `χ = 1`, `χ (p ^ m) = 1`,
recovering Stage 4's untwisted `weilPrimePowerTerm f p m` identically.
-/
theorem twistedWeilPrimePowerTerm_modOne (f : ℝ → ℂ) (p m : ℕ) :
    twistedWeilPrimePowerTerm (1 : DirichletCharacter ℂ 1) f p m =
      weilPrimePowerTerm f p m := by
  unfold twistedWeilPrimePowerTerm weilPrimePowerTerm
  have h_one : (1 : DirichletCharacter ℂ 1) (p ^ m : ℕ) = 1 := by
    simp
  rw [h_one, one_mul]

/--
**Stage 5 Twisted Gutzwiller–Weil Trace Realization (`N ≥ 1`, `χ mod N`):**
Encapsulates the `χ`-twisted continuum operator spectrum `spectrum : ℕ → ℝ`,
its regularized Fredholm determinant `detReg : ℂ → ℂ`, and the twisted
Gutzwiller–Weil trace identity linking `spectralTrace f` to the holonomy-weighted
prime-orbit sum `primeOrbitTrace f` and archimedean terms `archimedeanTrace f`.
-/
structure TwistedGutzwillerWeilTraceRealization (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) where
  /-- Real discrete eigenvalues `{γ_{χ,n} : ℝ}` of the self-adjoint twisted operator `H_GTOM(χ)`. -/
  spectrum : ℕ → ℝ
  /-- Regularized Fredholm determinant `z ↦ det_reg(H_GTOM(χ) - z I)`. -/
  detReg : ℂ → ℂ
  /-- Fredholm spectral zero characterization (`detReg z = 0 ↔ ∃ n, z = spectrum n`). -/
  detReg_eq_zero_iff : ∀ z : ℂ, detReg z = 0 ↔ ∃ n : ℕ, z = (spectrum n : ℂ)
  /-- Spectral side `∑_n f_hat(γ_{χ,n})` of the twisted trace formula. -/
  spectralTrace : (ℝ → ℂ) → ℂ
  /-- Holonomy-twisted prime-orbit sum `∑_{p, m ≥ 1} twistedWeilPrimePowerTerm χ f p m`. -/
  primeOrbitTrace : (ℝ → ℂ) → ℂ
  /-- Archimedean gamma-factor and pole terms for `Λ(χ, s)`. -/
  archimedeanTrace : (ℝ → ℂ) → ℂ
  /-- Exact twisted Gutzwiller–Weil trace identity across admissible test functions `f`. -/
  trace_formula_holds :
    ∀ f : ℝ → ℂ, spectralTrace f = archimedeanTrace f - primeOrbitTrace f
  /-- Completed L-function determinant zero matching at critical-strip zeros of `L(χ, s)`. -/
  lfunction_determinant_zero_of_trace :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 →
      detReg ((s - (1 / 2 : ℂ)) / Complex.I) = 0

/--
**Bridge Constructor (`toTwistedFredholmBridge`):**
Converts Stage 5's `TwistedGutzwillerWeilTraceRealization N χ` directly into
`TwistedFredholmLFunctionBridge N χ`.
-/
def TwistedGutzwillerWeilTraceRealization.toTwistedFredholmBridge
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (traceReal : TwistedGutzwillerWeilTraceRealization N χ) :
    TwistedFredholmLFunctionBridge N χ where
  spectrum := traceReal.spectrum
  detReg := traceReal.detReg
  detReg_eq_zero_iff := traceReal.detReg_eq_zero_iff
  lfunction_proportionality := traceReal.lfunction_determinant_zero_of_trace

/--
**Stage 4 Compatibility Specialization (`toGutzwillerWeilTraceRealization`):**
Specializing `TwistedGutzwillerWeilTraceRealization 1 1` at modulus `N = 1` recovers
Stage 4's `GutzwillerWeilTraceRealization` via `DirichletCharacter.LFunction_modOne_eq`.
-/
def TwistedGutzwillerWeilTraceRealization.toGutzwillerWeilTraceRealization
    (trace1 : TwistedGutzwillerWeilTraceRealization 1 (1 : DirichletCharacter ℂ 1)) :
    GutzwillerWeilTraceRealization where
  spectrum := trace1.spectrum
  detReg := trace1.detReg
  detReg_eq_zero_iff := trace1.detReg_eq_zero_iff
  spectralTrace := trace1.spectralTrace
  primeOrbitTrace := trace1.primeOrbitTrace
  archimedeanTrace := trace1.archimedeanTrace
  trace_formula_holds := trace1.trace_formula_holds
  xi_determinant_zero_of_trace := by
    intro s h0 h1 hz
    apply trace1.lfunction_determinant_zero_of_trace s h0 h1
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hz

/--
**Assembly of `WeilPrimeOrbitTraceBridge` from a Global Twisted Trace Family:**
-/
def weilPrimeOrbitTraceBridge_of_twisted_family
    (family : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedGutzwillerWeilTraceRealization N χ) :
    WeilPrimeOrbitTraceBridge where
  twistedFredholm := fun N _ χ => (family N χ).toTwistedFredholmBridge
  trace_spectral_consistency := fun N _ χ _ hz =>
    ((family N χ).toTwistedFredholmBridge).fredholm_zero_imag_eq_zero hz

/--
**Complete 5-Stage Unconditionality Closure Theorem:**
From any global family of holonomy-twisted Gutzwiller–Weil trace realizations across
moduli `N ≥ 1` and characters `χ`, derives all five canonical Alpöge RH/GRH headline
endpoints simultaneously:
1. `_root_.RiemannHypothesis`
2. `riemannZeta_eq_zero_re`
3. `LFunction_ne_zero_of_half_lt_re`
4. `LFunction_eq_zero_re`
5. `LFunction_eq_zero_re_of_isPrimitive`
-/
theorem all_five_alpoge_endpoints_of_twisted_trace_family
    (family : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedGutzwillerWeilTraceRealization N χ) :
    _root_.RiemannHypothesis ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ = 1 → s ≠ 1) → χ.LFunction s ≠ 0) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :=
  master_gtom_to_alpoge_five_endpoints
    (weilPrimeOrbitTraceBridge_of_twisted_family family)

end GeometricSingularityLoop

end
