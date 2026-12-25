module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import GeometricSingularityLoop.WeilExplicitFunctional
public import GeometricSingularityLoop.TwistedContinuumGRH

/-!
# Module 85: Dirichlet-Twisted Guinand–Weil Arithmetic Functional & Character-Level Positivity
- Extends Module 84 (`WeilExplicitFunctional`) to Dirichlet characters `χ : DirichletCharacter ℂ N`.
- Defines the twisted prime-orbit weight `w_χ(n) = χ(n) · Λ(n) / √n`.
- Proves the unconditional unit-circle bound `‖w_χ(n)‖ ≤ Λ(n) / √n` (majorization by untwisted Weil weights).
- Proves unconditional cutoff domination `‖W_prime(N, χ, h)‖ ≤ W_prime(N, |h|)`.
- Proves unconditional twisted spectral Weil positivity `∑_k ‖g_hat(γ_{χ,k})‖² ≥ 0`.
-/

@[expose] public section

namespace GeometricSingularityLoop

open ArithmeticFunction Complex DirichletCharacter

/-- Dirichlet-twisted prime-orbit weight `w_χ(n) = χ(n) · (Λ(n) / √n)` for `χ : DirichletCharacter ℂ N`. -/
noncomputable def twistedWeilPrimeWeight {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ n * (weilPrimeWeight n : ℂ)

/-- Unconditional norm bound `‖w_χ(n)‖ ≤ Λ(n) / √n` for every Dirichlet character `χ` and integer `n`. -/
theorem norm_twistedWeilPrimeWeight_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖twistedWeilPrimeWeight χ n‖ ≤ weilPrimeWeight n := by
  unfold twistedWeilPrimeWeight
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weilPrimeWeight_nonneg n)]
  have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  exact mul_le_of_le_one_left (weilPrimeWeight_nonneg n) hχ

/-- Finite-cutoff Dirichlet-twisted Guinand–Weil prime-orbit sum `W_prime(N, χ, h)`. -/
noncomputable def twistedWeilPrimeOrbitCutoffSum {N : ℕ} (χ : DirichletCharacter ℂ N)
    (M : ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 M,
    twistedWeilPrimeWeight χ n * (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))

/-- Unconditional triangle-inequality majorization `‖W_prime(N, χ, h)‖ ≤ W_prime(N, |h|)`. -/
theorem norm_twistedWeilPrimeOrbitCutoffSum_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    (M : ℕ) (h : ℝ → ℂ) :
    ‖twistedWeilPrimeOrbitCutoffSum χ M h‖ ≤
      weilPrimeOrbitCutoffSum M (fun u => ‖h u‖) := by
  unfold twistedWeilPrimeOrbitCutoffSum weilPrimeOrbitCutoffSum
  calc
    ‖∑ n ∈ Finset.Icc 2 M,
        twistedWeilPrimeWeight χ n * (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))‖
      ≤ ∑ n ∈ Finset.Icc 2 M,
          ‖twistedWeilPrimeWeight χ n * (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 M,
          weilPrimeWeight n * (‖h (Real.log (n : ℝ))‖ + ‖h (-Real.log (n : ℝ))‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul]
        refine mul_le_mul (norm_twistedWeilPrimeWeight_le χ n) (norm_add_le _ _)
          (norm_nonneg _) (weilPrimeWeight_nonneg n)

/-- Character-twisted spectral Weil quadratic form `W_spec(χ, g) = ∑_{k ∈ S} ‖g_hat(γ_{χ,k})‖²`. -/
noncomputable def twistedSpectralWeilQuadraticForm {N : ℕ} (_χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) : ℝ :=
  spectralWeilQuadraticForm S g_hat γ_χ

/-- Unconditional character-twisted spectral Weil positivity `W_spec(χ, g) ≥ 0`. -/
theorem twistedSpectralWeilQuadraticForm_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) :
    0 ≤ twistedSpectralWeilQuadraticForm χ S g_hat γ_χ :=
  spectralWeilQuadraticForm_nonneg S g_hat γ_χ

/-- Granular character-twisted Guinand–Weil trace decomposition structure for `L(s, χ)`. -/
structure TwistedGranularWeilTraceDecomposition (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N)
    (traceReal : TwistedGutzwillerWeilTraceRealization N χ) where
  W_arch_χ : (ℝ → ℂ) → ℂ
  W_pole_χ : (ℝ → ℂ) → ℂ
  W_prime_limit_χ : (ℝ → ℂ) → ℂ
  principal_pole_vanishes_of_ne_one : χ ≠ 1 → ∀ h : ℝ → ℂ, W_pole_χ h = 0

/-- Master Module 85 theorem: unconditional character-twisted prime majorization & spectral positivity. -/
theorem mod85_twisted_weil_majorization_and_spectral_positivity
    {N : ℕ} (χ : DirichletCharacter ℂ N) (M : ℕ) (h : ℝ → ℂ)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) :
    (‖twistedWeilPrimeOrbitCutoffSum χ M h‖ ≤
      weilPrimeOrbitCutoffSum M (fun u => ‖h u‖)) ∧
    (0 ≤ twistedSpectralWeilQuadraticForm χ S g_hat γ_χ) :=
  ⟨norm_twistedWeilPrimeOrbitCutoffSum_le χ M h,
   twistedSpectralWeilQuadraticForm_nonneg χ S g_hat γ_χ⟩

end GeometricSingularityLoop

end
