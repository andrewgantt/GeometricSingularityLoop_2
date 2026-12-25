module

public import Mathlib.NumberTheory.Chebyshev
public import GeometricSingularityLoop.ExplicitWeilMaster

@[expose] public section

/-!
# Explicit Prime-Orbit & Chebyshev $\psi(x)$ Bridge

Connects the Guinand–Weil prime-orbit functional in `ExplicitWeilMaster`
directly to Mathlib's `ArithmeticFunction.vonMangoldt` ($\Lambda(n)$) and
Chebyshev's second function `Chebyshev.psi` ($\psi(x) = \sum_{n \le x} \Lambda(n)$),
proving unconditional symmetry, nonnegativity, step-difference, and Abel
summation-by-parts identities with zero custom axioms.
-/

namespace GeometricSingularityLoop

open ArithmeticFunction Chebyshev

/-- **Truncated Guinand–Weil Prime-Orbit Sum (`W_prime^{(N)}(f)`):**
Evaluates the prime-power trace over `n ∈ Finset.Icc 1 N` weighted by
`Λ(n) / √n` against the logarithmic test pair `f (Real.log n) + f (-Real.log n)`. -/
noncomputable def vonMangoldtPrimeOrbitSum (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
      (f (Real.log (n : ℝ)) + f (-Real.log (n : ℝ)))

/-- **Real-Valued Truncated Prime-Orbit Sum:** -/
noncomputable def vonMangoldtRealPrimeOrbitSum (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (Λ n / Real.sqrt (n : ℝ)) *
      (g (Real.log (n : ℝ)) + g (-Real.log (n : ℝ)))

/-- **Even-Test Reflection Identity (`f (-u) = f u → W_prime^{(N)}(f) = 2 ∑ (Λ(n)/√n) f(log n)`):** -/
theorem vonMangoldtPrimeOrbitSum_of_even
    (N : ℕ) {f : ℝ → ℂ} (heven : ∀ u : ℝ, f (-u) = f u) :
    vonMangoldtPrimeOrbitSum N f =
      2 * ∑ n ∈ Finset.Icc 1 N,
        (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) * f (Real.log (n : ℝ)) := by
  unfold vonMangoldtPrimeOrbitSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [heven (Real.log (n : ℝ))]
  ring

/-- **Unconditional Nonnegativity for Nonnegative Real Test Functions:** -/
theorem vonMangoldtRealPrimeOrbitSum_nonneg
    (N : ℕ) {g : ℝ → ℝ} (hg : ∀ u : ℝ, 0 ≤ g u) :
    0 ≤ vonMangoldtRealPrimeOrbitSum N g := by
  unfold vonMangoldtRealPrimeOrbitSum
  refine Finset.sum_nonneg fun n _ => ?_
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg hΛ hsqrt
  have hg_sum : 0 ≤ g (Real.log (n : ℝ)) + g (-Real.log (n : ℝ)) :=
    add_nonneg (hg _) (hg _)
  exact mul_nonneg hw hg_sum

/-- **Chebyshev $\psi$ Step-Difference Identity (`ψ(n + 1) - ψ(n) = Λ(n + 1)`):** -/
theorem chebyshev_psi_nat_succ_sub (n : ℕ) :
    psi ((n + 1 : ℕ) : ℝ) - psi (n : ℝ) = Λ (n + 1) := by
  rw [Chebyshev.psi_eq_sum_Icc ((n + 1 : ℕ) : ℝ), Chebyshev.psi_eq_sum_Icc (n : ℝ)]
  simp only [Nat.floor_natCast]
  have hIcc : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 0 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  ring

/-- **Discrete Abel Summation-by-Parts Identity for $\Lambda(n)$ and Chebyshev $\psi(n)$:**
Relates any weighted von Mangoldt sum `∑ n ∈ Icc 1 N, Λ n * g n` directly to
Chebyshev's `psi` function via discrete summation by parts. -/
theorem vonMangoldt_abel_summation
    (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * g n =
      psi (N : ℝ) * g N -
        ∑ n ∈ Finset.Icc 1 (N - 1), psi (n : ℝ) * (g (n + 1) - g n) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  induction M with
  | zero =>
    simp [Chebyshev.psi_one]
  | succ m ih =>
    have hIcc_succ : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hIcc_sub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_sub : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih
    rw [hIcc_succ, Finset.sum_insert hnotmem, ih]
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub, hIcc_sub, Finset.sum_insert hnotmem_sub]
    have hstep := chebyshev_psi_nat_succ_sub (m + 1)
    have hcast1 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : (m + 1 + 1 : ℕ) = m + 2 := by omega
    rw [hcast1, hcast2] at hstep
    rw [Nat.succ_eq_add_one, hcast1]
    rw [← hstep]
    ring

/-- **Chebyshev Upper Envelope on Prime-Orbit Weights (`ψ(N) ≤ π(N) * log N`):** -/
theorem chebyshev_psi_le_primeCounting_mul_log (N : ℕ) :
    psi (N : ℝ) ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) :=
  Chebyshev.psi_le_primeCounting_mul_log N

end GeometricSingularityLoop

end
