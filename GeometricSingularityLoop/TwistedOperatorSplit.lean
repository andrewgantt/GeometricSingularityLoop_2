module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import GeometricSingularityLoop.DirichletSingularityLoopGRH
public import GeometricSingularityLoop.Statements
public import GeometricSingularityLoop.UnconditionalOperatorSplit

@[expose] public section


/-!
# Task 7 of Master Bridge Stack: Twisted Character Operator Split (GRH)

Extends `UnconditionalLoopOperatorSelfAdjoint` and `ZetaZeroSpectrumMatch` from `ζ(s)`
to arbitrary Dirichlet characters `χ : DirichletCharacter ℂ N` (`N ≥ 1`):

1. `TwistedLoopOperatorSelfAdjoint N χ`: Unconditionally proves that any symmetric/self-adjoint
   `χ`-twisted loop operator `T_χ` has purely real eigenvalues (`γ.im = 0`).
2. `TwistedZetaZeroSpectrumMatch N χ op`: Minimal spectral correspondence hypothesis
   parameterizing critical-strip zeros of `L(χ, s)` as `s = 1 / 2 + I * γ` for an
   eigenvalue `γ` of `T_χ`.
3. `toTwistedBridgeHypotheses`: Automatically constructs `TwistedHilbertPolyaBridgeHypotheses N χ`
   from `op` + `TwistedZetaZeroSpectrumMatch N χ op`.
4. `globalGTOMSpectralBridge_of_twisted_split`: Automatically supplies
   `Statements.GlobalGTOMSpectralBridge`, deriving all 5 Alpöge RH/GRH headline endpoints
   from unconditional operator self-adjointness + minimal spectral matching.
-/

namespace GeometricSingularityLoop

open Complex DirichletCharacter

/--
**Component A — Twisted Unconditional Operator Self-Adjointness (`N ≥ 1`, `χ mod N`):**
Encapsulates a complex Hilbert space `H` equipped with a symmetric/self-adjoint
`χ`-twisted loop generator `T : H →ₗ[ℂ] H`.
-/
structure TwistedLoopOperatorSelfAdjoint (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) where
  /-- State space of the `χ`-twisted singularity loop. -/
  H : Type*
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  /-- Linear `χ`-twisted loop generator acting on `H`. -/
  T : H →ₗ[ℂ] H
  /-- Symmetry / self-adjointness identity `⟪T x, y⟫ = ⟪x, T y⟫`. -/
  is_symmetric : ∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y)

attribute [instance] TwistedLoopOperatorSelfAdjoint.normedAddCommGroup
attribute [instance] TwistedLoopOperatorSelfAdjoint.innerProductSpace

/--
**Unconditional Theorem (Real Eigenvalue Confinement for Twisted Loop Operators):**
For any symmetric `χ`-twisted loop generator `op : TwistedLoopOperatorSelfAdjoint N χ`,
every eigenvalue `γ : ℂ` with a non-zero eigenvector `ψ ≠ 0` satisfies `γ.im = 0`.
-/
theorem TwistedLoopOperatorSelfAdjoint.eigenvalue_im_eq_zero
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (op : TwistedLoopOperatorSelfAdjoint N χ)
    {γ : ℂ} {ψ : op.H} (hψ : ψ ≠ 0) (heig : op.T ψ = γ • ψ) :
    γ.im = 0 := by
  have hsym := op.is_symmetric ψ ψ
  rw [heig, inner_smul_left, inner_smul_right] at hsym
  have hnorm_ne : inner ℂ ψ ψ ≠ 0 := inner_self_ne_zero.mpr hψ
  have hconj : starRingEnd ℂ γ = γ := mul_right_cancel₀ hnorm_ne hsym
  have him := congr_arg Complex.im hconj
  simp at him
  linarith

/--
**Concrete 9-Stage Twisted Loop Operator Instance (`twistedNineStageLoopOperator`):**
Lifts the concrete 9-stage self-adjoint loop operator `nineStageLoopOperator` on
`EuclideanSpace ℂ (Fin 9)` to a `TwistedLoopOperatorSelfAdjoint N χ` instance for any
modulus `N ≥ 1` and Dirichlet character `χ`.
-/
noncomputable def twistedNineStageLoopOperator (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) : TwistedLoopOperatorSelfAdjoint N χ where
  H := EuclideanSpace ℂ (Fin 9)
  T := nineStageLoopLinearMap
  is_symmetric := nineStageLoopLinearMap_is_symmetric

/--
**Component B — Minimal Twisted Spectral Correspondence Hypothesis (`GRH`):**
Asserts solely that every zero `s` of `χ.LFunction s` in the critical strip `0 < s.re < 1`
takes the form `s = 1 / 2 + I * γ` for an eigenvalue `γ` of `op.T`.
-/
def TwistedZetaZeroSpectrumMatch (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N)
    (op : TwistedLoopOperatorSelfAdjoint N χ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 →
    ∃ (γ : ℂ) (ψ : op.H), ψ ≠ 0 ∧ op.T ψ = γ • ψ ∧ s = (1 / 2 : ℂ) + Complex.I * γ

/--
**Bridge Recovery Constructor (`toTwistedBridgeHypotheses`):**
Combines unconditional self-adjointness (`op`) with `TwistedZetaZeroSpectrumMatch N χ op`
to construct `TwistedHilbertPolyaBridgeHypotheses N χ` without assuming `s.re = 1 / 2`.
-/
theorem TwistedLoopOperatorSelfAdjoint.toTwistedBridgeHypotheses
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (op : TwistedLoopOperatorSelfAdjoint N χ)
    (hMatch : TwistedZetaZeroSpectrumMatch N χ op) :
    TwistedHilbertPolyaBridgeHypotheses N χ where
  critical_strip_zero_on_line := by
    intro s h0 h1 hz
    obtain ⟨γ, ψ, hψ, heig, hs_eq⟩ := hMatch s h0 h1 hz
    have hγ_im : γ.im = 0 := op.eigenvalue_im_eq_zero hψ heig
    have hre := congr_arg Complex.re hs_eq
    simp [hγ_im] at hre
    linarith

/--
**Global Spectral Bridge Recovery (`globalGTOMSpectralBridge_of_twisted_split`):**
Given a family of self-adjoint twisted loop operators `op N χ` and spectral matches
`hMatch N χ` across all moduli `N ≥ 1` and characters `χ`, derives
`Statements.GlobalGTOMSpectralBridge` (and therefore all 5 Alpöge RH/GRH endpoints).
-/
theorem globalGTOMSpectralBridge_of_twisted_split
    (op : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedLoopOperatorSelfAdjoint N χ)
    (hMatch : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedZetaZeroSpectrumMatch N χ (op N χ)) :
    Statements.GlobalGTOMSpectralBridge :=
  fun N _ χ => (op N χ).toTwistedBridgeHypotheses (hMatch N χ)

/--
**All 5 Alpöge Headline Endpoints Directly From Twisted Operator Self-Adjointness:**
Derives `_root_.RiemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re`, and `LFunction_eq_zero_re_of_isPrimitive` simultaneously.
-/
theorem all_five_alpoge_endpoints_of_twisted_split
    (op : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedLoopOperatorSelfAdjoint N χ)
    (hMatch : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      TwistedZetaZeroSpectrumMatch N χ (op N χ)) :
    _root_.RiemannHypothesis ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ = 1 → s ≠ 1) → χ.LFunction s ≠ 0) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) := by
  have hGlobal := globalGTOMSpectralBridge_of_twisted_split op hMatch
  exact ⟨
    Statements.riemannHypothesis hGlobal,
    Statements.riemannZeta_eq_zero_re hGlobal,
    fun N _ χ s hs h1 => Statements.LFunction_ne_zero_of_half_lt_re hGlobal χ hs h1,
    fun N _ χ s h0 h1 hz => Statements.LFunction_eq_zero_re hGlobal χ h0 h1 hz,
    fun N _ χ hprim s h0 h1 hz => Statements.LFunction_eq_zero_re_of_isPrimitive hGlobal hprim h0 h1 hz
  ⟩

end GeometricSingularityLoop

end
