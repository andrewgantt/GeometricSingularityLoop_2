module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace GeometricSingularityLoop

open ArithmeticFunction

noncomputable def twistedWeilPrimeOrbitCutoffSum
    {N : ℕ} (χ : DirichletCharacter ℂ N) (M : ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M,
    (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) * χ (n : ZMod N) *
      (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))

noncomputable def arithmeticProgressionWeilCutoffSum
    (N : ℕ) (a : ZMod N) (M : ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M,
    if (n : ZMod N) = a then
      (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
        (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))
    else 0

noncomputable def twistedSpectralWeilQuadraticForm
    {N : ℕ} (_χ : DirichletCharacter ℂ N) {ι : Type*}
    (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ‖g_hat (γ_χ i)‖ ^ 2

theorem twistedSpectralWeilQuadraticForm_nonneg
    {N : ℕ} (χ : DirichletCharacter ℂ N) {ι : Type*}
    (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) :
    0 ≤ twistedSpectralWeilQuadraticForm χ S g_hat γ_χ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_inv_mul_twistedWeilPrimeOrbitCutoffSum_eq_totient_mul
    {N : ℕ} [NeZero N] [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ)]
    (a : (ZMod N)ˣ) (M : ℕ) (h : ℝ → ℂ) :
    (∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * twistedWeilPrimeOrbitCutoffSum ψ M h) =
      (Nat.totient N : ℂ) * arithmeticProgressionWeilCutoffSum N (a : ZMod N) M h := by
  unfold twistedWeilPrimeOrbitCutoffSum arithmeticProgressionWeilCutoffSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  set w : ℂ :=
    (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
      (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ)))
  have hfactor :
      (∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * (w * ψ (n : ZMod N))) =
        w * ∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * ψ (n : ZMod N) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have hterm_eq :
      (∑ ψ : DirichletCharacter ℂ N,
        (ψ (a : ZMod N))⁻¹ *
          ((((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) * ψ (n : ZMod N) *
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
  split_ifs <;> ring

theorem mod89_dirichlet_orthogonality_weil_sifting_bridge
    {N : ℕ} [NeZero N] [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ)]
    (a : (ZMod N)ˣ) (M : ℕ) (h : ℝ → ℂ)
    (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ_χ : ι → ℝ) :
    ((∑ ψ : DirichletCharacter ℂ N, (ψ (a : ZMod N))⁻¹ * twistedWeilPrimeOrbitCutoffSum ψ M h) =
      (Nat.totient N : ℂ) * arithmeticProgressionWeilCutoffSum N (a : ZMod N) M h) ∧
    (0 ≤ twistedSpectralWeilQuadraticForm χ S g_hat γ_χ) :=
  ⟨sum_inv_mul_twistedWeilPrimeOrbitCutoffSum_eq_totient_mul a M h,
   twistedSpectralWeilQuadraticForm_nonneg χ S g_hat γ_χ⟩

end GeometricSingularityLoop

end
