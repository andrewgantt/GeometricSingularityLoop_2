module

public import GeometricSingularityLoop.ZetaFunctionalLogDerivBridge
public import GeometricSingularityLoop.ExplicitPrimeChebyshevBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology ArithmeticFunction BigOperators

/-- **Unique Prime-Power Factorization Injectivity (`p₁ ^ (m₁ + 1) = p₂ ^ (m₂ + 1) → p₁ = p₂ ∧ m₁ = m₂`):** -/
theorem prime_pow_succ_inj {p₁ p₂ m₁ m₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (heq : p₁ ^ (m₁ + 1) = p₂ ^ (m₂ + 1)) :
    p₁ = p₂ ∧ m₁ = m₂ := by
  have hdvd : p₁ ∣ p₂ ^ (m₂ + 1) := by
    rw [← heq]
    exact dvd_pow_self p₁ (Nat.succ_ne_zero m₁)
  have hp_eq : p₁ = p₂ :=
    (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  subst hp_eq
  have hm_eq : m₁ + 1 = m₂ + 1 :=
    Nat.pow_right_injective hp₁.two_le heq
  exact ⟨rfl, Nat.succ.inj hm_eq⟩

/-- **Exact Termwise Identification (`vonMangoldt` Term at `p ^ (m + 1)` Equals `weilPrimePowerTerm`):** -/
theorem vonMangoldt_term_at_prime_pow_eq_weilPrimePowerTerm
    {p m : ℕ} (hp : p.Prime) (f : ℝ → ℂ) :
    (((ArithmeticFunction.vonMangoldt (p ^ (m + 1)) /
        Real.sqrt ((p ^ (m + 1) : ℕ) : ℝ) : ℝ) : ℂ)) *
      (f (Real.log ((p ^ (m + 1) : ℕ) : ℝ)) + f (-Real.log ((p ^ (m + 1) : ℕ) : ℝ))) =
    weilPrimePowerTerm f p (m + 1) := by
  rw [vonMangoldt_prime_pow_orbit_term hp (Nat.succ_pos m) f]
  rfl

/-- **Finite Bijection Between Prime Powers `≤ N` and Filtered Pairs `(p, m)`:**
For any `pw : PaleyWienerTestFunction`, the finite `vonMangoldt` sum over `1 ≤ n ≤ ⌊exp A⌋₊`
equals the finite double prime-power sum `explicitPrimeOrbitTrace pw.f`. -/
theorem vonMangoldtPrimeOrbitSum_eq_explicitPrimeOrbitTrace
    (pw : PaleyWienerTestFunction) :
    vonMangoldtPrimeOrbitSum (Nat.floor (Real.exp pw.A)) pw.f =
      explicitPrimeOrbitTrace pw.f := by
  classical
  set N : ℕ := Nat.floor (Real.exp pw.A)
  rw [vonMangoldtPrimeOrbitSum_eq_sum_filter_isPrimePow N pw.f,
      explicitPrimeOrbitTrace_eq_finite_sum pw]
  let P : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let M : Finset ℕ := Finset.range N
  let S_pairs : Finset (ℕ × ℕ) := (P ×ˢ M).filter (fun pm => pm.1 ^ (pm.2 + 1) ≤ N)
  -- First show the double sum over `P ×ˢ M` restricts to `S_pairs` (larger powers vanish by support).
  have hdouble :
      (∑ p ∈ P, ∑ m ∈ M, weilPrimePowerTerm pw.f p (m + 1)) =
      ∑ pm ∈ S_pairs, weilPrimePowerTerm pw.f pm.1 (pm.2 + 1) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    rintro ⟨p, m⟩ hpm hnot
    have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hpm).1).2
    have hgt_nat : N < p ^ (m + 1) := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hpm, hle⟩)
    have hgt_real : Real.exp pw.A < (p : ℝ) ^ (m + 1) := by
      have h1 : Real.exp pw.A < ((p ^ (m + 1) : ℕ) : ℝ) :=
        (Nat.floor_lt (Real.exp_pos pw.A).le).mp hgt_nat
      simpa [Nat.cast_pow] using h1
    exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw hp hgt_real
  rw [hdouble]
  -- Now establish the exact bijection `pm ↦ pm.1 ^ (pm.2 + 1)` from `S_pairs` to `(Icc 1 N).filter IsPrimePow`.
  symm
  refine Finset.sum_bij (fun pm _ => pm.1 ^ (pm.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, m⟩ hpm
    have hpm' := Finset.mem_filter.mp hpm
    have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hpm'.1).1).2
    have hpos : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp.pos
    have hpp : IsPrimePow (p ^ (m + 1)) := hp.isPrimePow.pow (Nat.succ_ne_zero m)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hpm'.2⟩, hpp⟩
  · rintro ⟨p₁, m₁⟩ h₁ ⟨p₂, m₂⟩ h₂ heq
    have hp₁ : p₁.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).2
    have hp₂ : p₂.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1).2
    obtain ⟨rfl, rfl⟩ := prime_pow_succ_inj hp₁ hp₂ heq
    rfl
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
    obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hn'.2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    change p ^ (m + 1) ≤ N at hn_le
    have hp_le_n : p ≤ p ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) p
    have hm_lt_n : m < p ^ (m + 1) := by
      have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (m + 1) ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp_nat.two_le _
      omega
    refine ⟨(p, m), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hn_le⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_nat⟩
    · exact Finset.mem_range.mpr (by omega)
  · rintro ⟨p, m⟩ hpm
    have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpm).1).1).2
    exact (vonMangoldt_term_at_prime_pow_eq_weilPrimePowerTerm hp pw.f).symm

/-- **Unconditional Exact Identification of the Infinite von Mangoldt Sum with `explicitPrimeOrbitTrace`:** -/
theorem vonMangoldt_tsum_eq_explicitPrimeOrbitTrace
    (pw : PaleyWienerTestFunction) :
    (∑' n : ℕ,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ)))) =
      explicitPrimeOrbitTrace pw.f := by
  set N : ℕ := Nat.floor (Real.exp pw.A)
  have htsum :
      (∑' n : ℕ,
          if n = 0 then (0 : ℂ)
          else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 N,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ))) := by
    apply tsum_eq_sum
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0]
      have hgt_nat : N < n := by
        by_contra hle
        push Not at hle
        exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
      have hgt : Real.exp pw.A < (n : ℝ) := (Nat.floor_lt (Real.exp_pos pw.A).le).mp hgt_nat
      have hlog : pw.A < Real.log (n : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos pw.A) hgt
        rwa [Real.log_exp] at this
      have hpos : 0 < Real.log (n : ℝ) := lt_trans pw.hA hlog
      have hf1 : pw.f (Real.log (n : ℝ)) = 0 :=
        pw.support_subset _ (by rw [abs_of_pos hpos]; exact hlog)
      have hf2 : pw.f (-Real.log (n : ℝ)) = 0 :=
        pw.support_subset _ (by rw [abs_neg, abs_of_pos hpos]; exact hlog)
      rw [hf1, hf2, add_zero, mul_zero]
  rw [htsum, ← vonMangoldtPrimeOrbitSum_eq_explicitPrimeOrbitTrace pw]
  unfold vonMangoldtPrimeOrbitSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
  rw [ite_eq_right hn0]

/-- **Unconditional Exact Evaluation of the Two-Sided Vertical Contour Integral to `-explicitPrimeOrbitTrace pw.f`:** -/
theorem twoSided_vertical_primeOrbit_sum_eq_neg_explicitPrimeOrbitTrace
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          weilZetaContourIntegrand pw.reflect (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      -explicitPrimeOrbitTrace pw.f := by
  rw [twoSided_vertical_primeOrbit_sum_eq pw hσ₀, vonMangoldt_tsum_eq_explicitPrimeOrbitTrace pw]

/-- **Unconditional Asymptotic Convergence (`T → +∞`) to `-explicitPrimeOrbitTrace pw.f`:** -/
theorem tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Tendsto
      (fun T : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            weilZetaContourIntegrand pw.reflect (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (-explicitPrimeOrbitTrace pw.f)) := by
  rw [← vonMangoldt_tsum_eq_explicitPrimeOrbitTrace pw]
  exact tendsto_twoSided_primeOrbit_vertical_sum pw hσ₀

end GeometricSingularityLoop
