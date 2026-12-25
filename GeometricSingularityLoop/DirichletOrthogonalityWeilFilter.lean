module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Chebyshev
public import GeometricSingularityLoop.TwistedWeilExplicitFunctional

@[expose] public section

/-!
# Dirichlet Character Orthogonality & Twisted Weil Prime-Orbit Filter (Module 89)

Connects Dirichlet character orthogonality over `(ZMod N)ˣ` directly to
truncated twisted Guinand–Weil prime-orbit functionals (`TwistedWeilExplicitFunctional`),
sifting twisted sums into arithmetic progressions `n ≡ a (mod N)` alongside
unconditional twisted spectral quadratic-form positivity (`0 ≤ ∑_i ‖g_hat (γ_χ i)‖ ^ 2`).
-/

namespace GeometricSingularityLoop

open ArithmeticFunction

/-- **Arithmetic Progression Truncated Prime-Orbit Cutoff Sum (`n ≡ a (mod N)`):** -/
noncomputable def arithmeticProgressionWeilCutoffSum
    (N : ℕ) (a : ZMod N) (M : ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 M,
    if (n : ZMod N) = a then
      ((weilPrimeWeight n : ℝ) : ℂ) *
        (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))
    else 0

/-- **Dirichlet Character Orthogonality Sifting for Twisted Weil Prime-Orbit Sums:**
Proves unconditionally for every modulus `N ≠ 0` and unit `a : (ZMod N)ˣ` that
averaging `(ψ a)⁻¹ * twistedWeilPrimeOrbitCutoffSum ψ M h` over all characters
`ψ : DirichletCharacter ℂ N` isolates the arithmetic progression `n ≡ a (mod N)`
scaled by `Nat.totient N`. -/
theorem sum_inv_mul_twistedWeilPrimeOrbitCutoffSum_eq_totient_mul
    {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (M : ℕ) (h : ℝ → ℂ) :
    (∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * twistedWeilPrimeOrbitCutoffSum ψ M h) =
      (Nat.totient N : ℂ) * arithmeticProgressionWeilCutoffSum N (a : ZMod N) M h := by
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  unfold twistedWeilPrimeOrbitCutoffSum twistedWeilPrimeWeight arithmeticProgressionWeilCutoffSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  set w : ℂ :=
    ((weilPrimeWeight n : ℝ) : ℂ) *
      (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))
  have hfactor :
      (∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * (w * ψ (n : ZMod N))) =
        w * ∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * ψ (n : ZMod N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have hterm_eq :
      (∑ ψ : DirichletCharacter ℂ N,
        (ψ (a : ZMod N))⁻¹ *
          ((ψ (n : ZMod N) * ((weilPrimeWeight n : ℝ) : ℂ)) *
            (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ))))) =
        w * ∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * ψ (n : ZMod N) := by
    rw [← hfactor]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [w]
    ring
  rw [hterm_eq]
  have horth :
      (∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * ψ (n : ZMod N)) =
        if (n : ZMod N) = (a : ZMod N) then (Nat.totient N : ℂ) else 0 := by
    simpa [eq_comm] using
      (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) a.isUnit (n : ZMod N))
  rw [horth]
  split_ifs with hna
  · ring
  · ring

/-- **Master Module 89 Theorem:**
Unified character-orthogonality sifting of twisted Weil prime-orbit sums into
arithmetic progressions alongside unconditional twisted spectral positivity. -/
theorem mod89_dirichlet_orthogonality_weil_sifting_bridge
    {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (M : ℕ) (h : ℝ → ℂ)
    (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) :
    ((∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * twistedWeilPrimeOrbitCutoffSum ψ M h) =
      (Nat.totient N : ℂ) * arithmeticProgressionWeilCutoffSum N (a : ZMod N) M h) ∧
    (0 ≤ twistedSpectralWeilQuadraticForm χ S g_hat γ_χ) :=
  ⟨sum_inv_mul_twistedWeilPrimeOrbitCutoffSum_eq_totient_mul a M h,
   twistedSpectralWeilQuadraticForm_nonneg χ S g_hat γ_χ⟩

end GeometricSingularityLoop

end
