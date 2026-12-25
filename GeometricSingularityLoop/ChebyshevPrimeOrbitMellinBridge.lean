module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import GeometricSingularityLoop.WeilExplicitFunctional
public import GeometricSingularityLoop.ExplicitPrimeChebyshevBridge
public import GeometricSingularityLoop.AdelicTraceDefectBridge

/-!
# Module 88: Chebyshev–Weil Mellin Kernel & Abel Summation Bridge
- Defines Chebyshev's `chebyshevPsiMellin(N) = ∑_{n ∈ Icc 1 N} Λ(n)` and the symmetrized
  Mellin-orbit kernel `K_h(n) = (h(log n) + h(-log n)) / √n`.
- Proves unconditional Abel partial summation:
  `W_prime(N, h) = ψ(N) K_h(N) - ∑_{n ∈ Ico 1 N} ψ(n) (K_h(n + 1) - K_h(n))`.
- Proves unconditional triangle bounds on `|W_prime(N, h)|` and links to `W_spec(g) ≥ 0`.
-/

@[expose] public section

namespace GeometricSingularityLoop

open ArithmeticFunction Complex

/-- Chebyshev's second function `ψ(N) = ∑_{n ∈ Icc 1 N} Λ(n)`. -/
noncomputable def chebyshevPsiMellin (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

/-- Unconditional Abel partial summation identity for `ψ(N)`:
    `∑_{n ∈ Icc 1 N} Λ(n) g(n) = ψ(N) g(N) - ∑_{n ∈ Ico 1 N} ψ(n) (g(n + 1) - g(n))`. -/
theorem chebyshev_mellin_abel_summation (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * g n) =
      chebyshevPsiMellin N * g N -
        ∑ n ∈ Finset.Ico 1 N, chebyshevPsiMellin n * (g (n + 1) - g n) := by
  induction N with
  | zero =>
    simp [chebyshevPsiMellin]
  | succ k ih =>
    have h_icc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have h_psi_succ :
        chebyshevPsiMellin (k + 1) = chebyshevPsiMellin k + ArithmeticFunction.vonMangoldt (k + 1) := by
      unfold chebyshevPsiMellin
      rw [h_icc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    cases k with
    | zero =>
      have h_ico0 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
      rw [h_ico0, Finset.sum_empty, h_psi_succ]
      simp [chebyshevPsiMellin]
    | succ m =>
      have h_ico : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h_ico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), h_psi_succ]
      ring

/-- Symmetrized Mellin-orbit test kernel `K_h(n) = (h(log n) + h(-log n)) / √n` for `n : ℕ`. -/
noncomputable def mellinOrbitKernel (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ))) / Real.sqrt (n : ℝ)

/-- Fundamental identity `Λ(n) · K_h(n) = w(n) · (h(log n) + h(-log n))` linking Chebyshev and Weil weights. -/
theorem vonMangoldt_mul_mellinOrbitKernel (h : ℝ → ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * mellinOrbitKernel h n =
      weilPrimeWeight n * (h (Real.log (n : ℝ)) + h (-Real.log (n : ℝ))) := by
  unfold mellinOrbitKernel weilPrimeWeight
  ring

/-- Vanishing of the `n = 1` summand `Λ(1) · K_h(1) = 0`. -/
theorem vonMangoldt_mul_mellinOrbitKernel_one (h : ℝ → ℝ) :
    ArithmeticFunction.vonMangoldt 1 * mellinOrbitKernel h 1 = 0 := by
  have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply]
    simp
  rw [h1, zero_mul]

/-- Exact sum alignment `∑_{n ∈ Icc 1 N} Λ(n) K_h(n) = W_prime(N, h)` for every `N : ℕ`. -/
theorem sum_Icc_one_vonMangoldt_mellin_eq_weilPrimeOrbitCutoffSum (N : ℕ) (h : ℝ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * mellinOrbitKernel h n) =
      weilPrimeOrbitCutoffSum N h := by
  cases N with
  | zero =>
    have h1 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have h2 : Finset.Icc 2 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    unfold weilPrimeOrbitCutoffSum
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
  | succ m =>
    have h_icc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : (1 : ℕ) ∉ Finset.Icc 2 (m + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h_icc, Finset.sum_insert h_not_mem, vonMangoldt_mul_mellinOrbitKernel_one, zero_add]
    unfold weilPrimeOrbitCutoffSum
    refine Finset.sum_congr rfl fun n _ => ?_
    exact vonMangoldt_mul_mellinOrbitKernel h n

/-- Unconditional Chebyshev–Weil Abel summation identity:
    `W_prime(N, h) = ψ(N) K_h(N) - ∑_{n ∈ Ico 1 N} ψ(n) (K_h(n + 1) - K_h(n))`. -/
theorem weilPrimeOrbitCutoffSum_eq_chebyshev_abel (N : ℕ) (h : ℝ → ℝ) :
    weilPrimeOrbitCutoffSum N h =
      chebyshevPsiMellin N * mellinOrbitKernel h N -
        ∑ n ∈ Finset.Ico 1 N,
          chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n) := by
  rw [← sum_Icc_one_vonMangoldt_mellin_eq_weilPrimeOrbitCutoffSum]
  exact chebyshev_mellin_abel_summation (mellinOrbitKernel h) N

/-- Unconditional triangle bound on `|W_prime(N, h)|` via Chebyshev `ψ(n)` and discrete Mellin increments. -/
theorem abs_weilPrimeOrbitCutoffSum_le_chebyshev_abel (N : ℕ) (h : ℝ → ℝ) :
    |weilPrimeOrbitCutoffSum N h| ≤
      |chebyshevPsiMellin N * mellinOrbitKernel h N| +
        ∑ n ∈ Finset.Ico 1 N,
          |chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)| := by
  rw [weilPrimeOrbitCutoffSum_eq_chebyshev_abel]
  calc
    |chebyshevPsiMellin N * mellinOrbitKernel h N -
        ∑ n ∈ Finset.Ico 1 N,
          chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)|
      ≤ |chebyshevPsiMellin N * mellinOrbitKernel h N| +
          |∑ n ∈ Finset.Ico 1 N,
            chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)| :=
        abs_sub _ _
    _ ≤ |chebyshevPsiMellin N * mellinOrbitKernel h N| +
          ∑ n ∈ Finset.Ico 1 N,
            |chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _

/-- Master Module 88 theorem: unified Chebyshev–Weil Abel representation, triangle bound,
    and unconditional spectral positivity `W_spec(g) ≥ 0`. -/
theorem mod88_chebyshev_weil_mellin_bridge
    (N : ℕ) (h : ℝ → ℝ)
    {ι : Type*} (S : Finset ι) (g_hat : ℝ → ℂ) (γ : ι → ℝ) :
    (weilPrimeOrbitCutoffSum N h =
      chebyshevPsiMellin N * mellinOrbitKernel h N -
        ∑ n ∈ Finset.Ico 1 N,
          chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)) ∧
    (|weilPrimeOrbitCutoffSum N h| ≤
      |chebyshevPsiMellin N * mellinOrbitKernel h N| +
        ∑ n ∈ Finset.Ico 1 N,
          |chebyshevPsiMellin n * (mellinOrbitKernel h (n + 1) - mellinOrbitKernel h n)|) ∧
    (0 ≤ spectralWeilQuadraticForm S g_hat γ) :=
  ⟨weilPrimeOrbitCutoffSum_eq_chebyshev_abel N h,
   abs_weilPrimeOrbitCutoffSum_le_chebyshev_abel N h,
   spectralWeilQuadraticForm_nonneg S g_hat γ⟩

end GeometricSingularityLoop

end
