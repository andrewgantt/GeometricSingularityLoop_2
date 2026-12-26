module

public import GeometricSingularityLoop.ExplicitWeilOperatorRealization

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Finiteness of Critical-Strip Zeros Up to Height `T` (`|Im(ρ)| ≤ T`):** -/
theorem finite_criticalStripZerosUpTo (T : ℝ) :
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ riemannZeta ρ = 0}.Finite := by
  by_cases hT : T < 0
  · refine Set.finite_empty.subset fun ρ hρ => ?_
    linarith [abs_nonneg ρ.im, hρ.2.2.1]
  · have hT_nn : 0 ≤ T := not_lt.mp hT
    let K : Set ℂ :=
      Complex.equivRealProdCLM.toHomeomorph.symm ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)
    have hK : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).image
        Complex.equivRealProdCLM.toHomeomorph.symm.continuous
    refine (finite_zeta_zeros_in_compact hK).subset fun ρ hρ => ?_
    refine ⟨?_, ?_, hρ.2.2.2⟩
    · refine ⟨(ρ.re, ρ.im), ⟨⟨hρ.1.le, hρ.2.1.le⟩, abs_le.mp hρ.2.2.1⟩, ?_⟩
      apply Complex.ext <;> simp
    · intro h1; have := congrArg Complex.re h1; simp at this; linarith [hρ.2.1]

/-- **Canonical `Finset ℂ` of All Critical-Strip Zeros with `|Im(ρ)| ≤ T`:** -/
noncomputable def criticalStripZerosUpTo (T : ℝ) : Finset ℂ :=
  (finite_criticalStripZerosUpTo T).toFinset

theorem mem_criticalStripZerosUpTo_iff (T : ℝ) (ρ : ℂ) :
    ρ ∈ criticalStripZerosUpTo T ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ riemannZeta ρ = 0 :=
  (finite_criticalStripZerosUpTo T).mem_toFinset

/-- **Exact Multiplicity-Weighted Riemann Zeta Zero-Counting Function `N_±(T)`:**
Counts all non-trivial zeros `0 < Re(ρ) < 1` with `|Im(ρ)| ≤ T`, weighted by their exact
analytic multiplicity `zetaZeroOrder ρ = analyticOrderNatAt zetaMulSubOne ρ ≥ 1`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ ρ ∈ criticalStripZerosUpTo T, zetaZeroOrder ρ

/-- **Vanishing of `zetaZeroCount T` for `T < 0`:** -/
theorem zetaZeroCount_eq_zero_of_neg {T : ℝ} (hT : T < 0) :
    zetaZeroCount T = 0 := by
  have hemp : criticalStripZerosUpTo T = ∅ := by
    ext ρ
    simp only [mem_criticalStripZerosUpTo_iff, Finset.notMem_empty, iff_false]
    intro h
    linarith [abs_nonneg ρ.im, h.2.2.1]
  unfold zetaZeroCount
  rw [hemp, Finset.sum_empty]

/-- **Monotonicity of `zetaZeroCount`:** -/
theorem zetaZeroCount_mono {T₁ T₂ : ℝ} (hle : T₁ ≤ T₂) :
    zetaZeroCount T₁ ≤ zetaZeroCount T₂ := by
  unfold zetaZeroCount
  refine Finset.sum_le_sum_of_subset fun ρ hρ => ?_
  rcases (mem_criticalStripZerosUpTo_iff T₁ ρ).mp hρ with ⟨h0, h1, him, hz⟩
  exact (mem_criticalStripZerosUpTo_iff T₂ ρ).mpr ⟨h0, h1, le_trans him hle, hz⟩

/-- **Conjugation Symmetry of `criticalStripZerosUpTo T`:** -/
theorem mem_criticalStripZerosUpTo_conj (T : ℝ) (ρ : ℂ) :
    starRingEnd ℂ ρ ∈ criticalStripZerosUpTo T ↔ ρ ∈ criticalStripZerosUpTo T := by
  have hhalf : ∀ z : ℂ, z ∈ criticalStripZerosUpTo T →
      starRingEnd ℂ z ∈ criticalStripZerosUpTo T := fun z hz => by
    rcases (mem_criticalStripZerosUpTo_iff T z).mp hz with ⟨h0, h1, him, hzz⟩
    have hne1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    refine (mem_criticalStripZerosUpTo_iff T _).mpr ⟨by simpa using h0, by simpa using h1,
      by simpa using him, ?_⟩
    rw [riemannZeta_conj hne1, hzz, map_zero]
  exact ⟨fun h => by simpa using hhalf _ h, hhalf ρ⟩

/-- **Helper: Subadditivity of Nonnegative Sums Over `Finset.biUnion`:** -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- **100% UNCONDITIONAL RIEMANN–VON MANGOLDT GLOBAL ZERO-COUNT UPPER BOUND (`N(T) = O(T log T)`):**
With ZERO extra hypotheses, there exists `C_rvm > 0` such that for all `T ≥ 2`,
`(zetaZeroCount T : ℝ) ≤ C_rvm * T * Real.log T`. -/
theorem exists_unconditional_riemannVonMangoldt_upper_bound :
    ∃ C_rvm : ℝ, 0 < C_rvm ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount T : ℝ) ≤ C_rvm * T * Real.log T := by
  classical
  obtain ⟨A_rvm, hA_pos, hA_bound⟩ := exists_unconditional_unitBand_zero_count
  refine ⟨3 * A_rvm, by positivity, fun T hT2 => ?_⟩
  have hT_nn : 0 ≤ T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  let M : ℕ := Nat.floor T + 1
  -- Every zero in `criticalStripZerosUpTo T` lies in `(Finset.range M).biUnion unitBandZeros`
  have hsub : criticalStripZerosUpTo T ⊆ (Finset.range M).biUnion unitBandZeros := by
    intro ρ hρ
    rcases (mem_criticalStripZerosUpTo_iff T ρ).mp hρ with ⟨h0, h1, him_le, hz⟩
    have hfl_le : Nat.floor |ρ.im| ≤ Nat.floor T := Nat.floor_mono him_le
    have hlt_M : Nat.floor |ρ.im| < M := by dsimp [M]; omega
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.im|, Finset.mem_range.mpr hlt_M, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨h0, h1, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _, hz⟩
  have hcast_eq : (zetaZeroCount T : ℝ) =
      ∑ ρ ∈ criticalStripZerosUpTo T, (zetaZeroOrder ρ : ℝ) := by
    unfold zetaZeroCount; push_cast; rfl
  have hsum1 : (zetaZeroCount T : ℝ) ≤
      ∑ n ∈ Finset.range M, ∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ) := by
    rw [hcast_eq]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
      (sum_biUnion_le_of_nonneg (Finset.range M) unitBandZeros (fun _ => Nat.cast_nonneg _))
  have hsum2 : (∑ n ∈ Finset.range M, ∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ)) ≤
      (M : ℝ) * (A_rvm * Real.log (T + 2)) := by
    calc (∑ n ∈ Finset.range M, ∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ))
        ≤ ∑ n ∈ Finset.range M, A_rvm * Real.log ((n : ℝ) + 2) :=
          Finset.sum_le_sum fun n _ => hA_bound n
      _ ≤ ∑ _n ∈ Finset.range M, A_rvm * Real.log (T + 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_lt : n < Nat.floor T + 1 := Finset.mem_range.mp hn
          have hn_le_fl : n ≤ Nat.floor T := Nat.lt_succ_iff.mp hn_lt
          have hn_le_T : (n : ℝ) ≤ T :=
            le_trans (Nat.cast_le.mpr hn_le_fl) (Nat.floor_le hT_nn)
          have hlog_le : Real.log ((n : ℝ) + 2) ≤ Real.log (T + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left hlog_le hA_pos.le
      _ = (M : ℝ) * (A_rvm * Real.log (T + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Bound `M ≤ (3 / 2) * T` and `log (T + 2) ≤ log (T ^ 2) = 2 * log T` for `T ≥ 2`
  have hM_le : (M : ℝ) ≤ (3 / 2) * T := by
    have hfl : (Nat.floor T : ℝ) ≤ T := Nat.floor_le hT_nn
    have hM_eq : (M : ℝ) = (Nat.floor T : ℝ) + 1 := by dsimp [M]; push_cast; ring
    linarith
  have hlog_T2 : Real.log (T + 2) ≤ 2 * Real.log T := by
    have hsq : T + 2 ≤ T ^ 2 := by nlinarith
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hsq
      _ = ((2 : ℕ) : ℝ) * Real.log T := Real.log_pow T 2
      _ = 2 * Real.log T := by norm_num
  calc (zetaZeroCount T : ℝ)
      ≤ (M : ℝ) * (A_rvm * Real.log (T + 2)) := le_trans hsum1 hsum2
    _ ≤ ((3 / 2) * T) * (A_rvm * (2 * Real.log T)) := by
        have h1 : A_rvm * Real.log (T + 2) ≤ A_rvm * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hlog_T2 hA_pos.le
        exact mul_le_mul hM_le h1 (mul_nonneg hA_pos.le (Real.log_nonneg (by linarith)))
          (by positivity)
    _ = (3 * A_rvm) * T * Real.log T := by ring

/-- **100% UNCONDITIONAL GENUS-1 CONVERGENCE EXPONENT (`p > 1`) FOR `(1 + |Im(ρ)|)^(-p)`:**
Proves for EVERY real `p > 1` (not merely `p = 2`) that
`∑' ρ : CriticalStripZero, ord_ρ(ζ) * (1 + |Im(ρ)|)^(-p) < ∞`! -/
theorem summable_criticalStripZero_inv_one_add_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : CriticalStripZero =>
      (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p)) := by
  classical
  obtain ⟨A_rvm, hA_pos, hA_bound⟩ := exists_unconditional_unitBand_zero_count
  let ε : ℝ := (p - 1) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h1_lt : 1 < p - ε := by dsimp [ε]; linarith
  -- Bound `log (n + 2) ≤ ε⁻¹ * 2^ε * (n + 1)^ε`
  let K_p : ℝ := A_rvm * ε⁻¹ * (2 : ℝ) ^ ε
  have hband_sum : Summable (fun n : ℕ => A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ)) ^ (-p)) := by
    have hbase : Summable (fun n : ℕ => K_p * ((n : ℝ) + 1) ^ (-(p - ε))) := by
      have h := Real.summable_nat_rpow_inv.mpr h1_lt
      have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (p - ε))⁻¹) 1).mpr h
      exact (hshift.congr fun n => by
        rw [Nat.cast_add, Nat.cast_one,
            Real.rpow_neg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]).mul_left K_p
    refine hbase.of_nonneg_of_le (fun n => by
      have : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity) (fun n => ?_)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog_rpow : Real.log ((n : ℝ) + 2) ≤ ε⁻¹ * ((n : ℝ) + 2) ^ ε := by
      have h1 : Real.log (((n : ℝ) + 2) ^ ε) ≤ ((n : ℝ) + 2) ^ ε :=
        le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn2_pos _)) (by linarith)
      rw [Real.log_rpow hn2_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul] at h2
    have hrpow_le : ((n : ℝ) + 2) ^ ε ≤ (2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε := by
      calc ((n : ℝ) + 2) ^ ε
          ≤ (2 * ((n : ℝ) + 1)) ^ ε :=
            Real.rpow_le_rpow hn2_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hε_pos.le
        _ = (2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε := Real.mul_rpow (by norm_num) hn1_pos.le
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ ε⁻¹ * (2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε := by
      calc Real.log ((n : ℝ) + 2) ≤ ε⁻¹ * ((n : ℝ) + 2) ^ ε := hlog_rpow
        _ ≤ ε⁻¹ * ((2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε) :=
            mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hε_pos.le)
        _ = ε⁻¹ * (2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε := by ring
    have hpow_comb : ((n : ℝ) + 1) ^ ε * (1 + (n : ℝ)) ^ (-p) = ((n : ℝ) + 1) ^ (-(p - ε)) := by
      rw [show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, ← Real.rpow_add hn1_pos]
      congr 1; ring
    calc A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ)) ^ (-p)
        ≤ A_rvm * (ε⁻¹ * (2 : ℝ) ^ ε * ((n : ℝ) + 1) ^ ε) * (1 + (n : ℝ)) ^ (-p) := by gcongr
      _ = K_p * (((n : ℝ) + 1) ^ ε * (1 + (n : ℝ)) ^ (-p)) := by dsimp [K_p]; ring
      _ = K_p * ((n : ℝ) + 1) ^ (-(p - ε)) := by rw [hpow_comb]
  refine summable_of_sum_le
    (c := ∑' n : ℕ, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ)) ^ (-p))
    (fun _ => by positivity) (fun F => ?_)
  let bands : Finset ℕ := F.image (fun ρ => Nat.floor |ρ.val.im|)
  have hgroup :
      ∑ ρ ∈ F, (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p) =
        ∑ n ∈ bands, ∑ ρ ∈ F.filter (fun ρ => Nat.floor |ρ.val.im| = n),
          (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p) :=
    (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem _ hρ) _).symm
  rw [hgroup]
  calc ∑ n ∈ bands, ∑ ρ ∈ F.filter (fun ρ => Nat.floor |ρ.val.im| = n),
          (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p)
      ≤ ∑ n ∈ bands, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ)) ^ (-p) := by
        refine Finset.sum_le_sum fun n _ => ?_
        let Fn := F.filter (fun ρ => Nat.floor |ρ.val.im| = n)
        have hle_band : ∀ ρ ∈ Fn,
            (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p) ≤
              (zetaZeroOrder ρ.val : ℝ) * (1 + (n : ℝ)) ^ (-p) := fun ρ hρ => by
          have hfl : Nat.floor |ρ.val.im| = n := (Finset.mem_filter.mp hρ).2
          have hn_le : (n : ℝ) ≤ |ρ.val.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
          have hrpow_anti : (1 + |ρ.val.im|) ^ (-p) ≤ (1 + (n : ℝ)) ^ (-p) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
          exact mul_le_mul_of_nonneg_left hrpow_anti (Nat.cast_nonneg _)
        have hsub : Fn.image Subtype.val ⊆ unitBandZeros n := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨ρ, hρ, rfl⟩
          have hfl : Nat.floor |ρ.val.im| = n := (Finset.mem_filter.mp hρ).2
          rw [mem_unitBandZeros_iff]
          exact ⟨ρ.property.1, ρ.property.2.1,
            by rw [← hfl]; exact Nat.floor_le (abs_nonneg _),
            by rw [← hfl]; exact Nat.lt_floor_add_one _, ρ.property.2.2⟩
        have hle_sum : (∑ w ∈ Fn.image Subtype.val, (zetaZeroOrder w : ℝ)) ≤
            ∑ w ∈ unitBandZeros n, (zetaZeroOrder w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        calc ∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p)
            ≤ ∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ) * (1 + (n : ℝ)) ^ (-p) :=
              Finset.sum_le_sum hle_band
          _ = (∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ)) * (1 + (n : ℝ)) ^ (-p) := by
              rw [← Finset.sum_mul]
          _ = (∑ w ∈ Fn.image Subtype.val, (zetaZeroOrder w : ℝ)) * (1 + (n : ℝ)) ^ (-p) := by
              rw [Finset.sum_image (f := fun w : ℂ => (zetaZeroOrder w : ℝ))
                (fun a _ b _ h => Subtype.ext h)]
          _ ≤ (∑ w ∈ unitBandZeros n, (zetaZeroOrder w : ℝ)) * (1 + (n : ℝ)) ^ (-p) :=
              mul_le_mul_of_nonneg_right hle_sum (Real.rpow_nonneg (by positivity) _)
          _ ≤ (A_rvm * Real.log ((n : ℝ) + 2)) * (1 + (n : ℝ)) ^ (-p) :=
              mul_le_mul_of_nonneg_right (hA_bound n) (Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑' n : ℕ, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ)) ^ (-p) :=
        hband_sum.sum_le_tsum bands fun n _ => by
          have : 0 ≤ Real.log ((n : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          positivity

/-- **100% UNCONDITIONAL GENUS-1 CONVERGENCE EXPONENT (`p > 1`) FOR `‖ρ‖^(-p)`:**
Proves for EVERY real `p > 1` that `∑' ρ : CriticalStripZero, ord_ρ(ζ) * ‖ρ‖^(-p) < ∞`,
certifying unconditionally that the non-trivial zeros of `riemannZeta` have order/convergence
exponent `≤ 1`! -/
theorem summable_criticalStripZero_inv_norm_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : CriticalStripZero =>
      (zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖ ^ (-p)) := by
  obtain ⟨d₀, hd₀_pos, hd₀_le1, hd₀⟩ := exists_criticalStripZero_norm_pos_lower_bound
  let C : ℝ := (2 / d₀) ^ p
  refine ((summable_criticalStripZero_inv_one_add_rpow hp).mul_left C).of_nonneg_of_le
    (fun _ => by positivity) (fun ρ => ?_)
  have h1 : 1 + |ρ.val.im| ≤ (2 / d₀) * ‖ρ.val‖ := by
    have hle1 : (1 : ℝ) ≤ (1 / d₀) * ‖ρ.val‖ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hd₀_pos]; linarith [hd₀ ρ]
    have hle2 : |ρ.val.im| ≤ (1 / d₀) * ‖ρ.val‖ := by
      have h1_le : (1 : ℝ) ≤ 1 / d₀ := by rw [le_div_iff₀ hd₀_pos]; linarith
      calc |ρ.val.im| ≤ ‖ρ.val‖ := Complex.abs_im_le_norm ρ.val
        _ = 1 * ‖ρ.val‖ := (one_mul _).symm
        _ ≤ (1 / d₀) * ‖ρ.val‖ := mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
    calc 1 + |ρ.val.im| ≤ (1 / d₀) * ‖ρ.val‖ + (1 / d₀) * ‖ρ.val‖ := add_le_add hle1 hle2
      _ = (2 / d₀) * ‖ρ.val‖ := by ring
  have hnorm_pos : 0 < ‖ρ.val‖ := lt_of_lt_of_le hd₀_pos (hd₀ ρ)
  have hrpow : ‖ρ.val‖ ^ (-p) ≤ C * (1 + |ρ.val.im|) ^ (-p) := by
    have h2 : (1 + |ρ.val.im|) ^ p ≤ ((2 / d₀) * ‖ρ.val‖) ^ p :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) hnorm_pos.le] at h2
    have h3 : (((2 / d₀) ^ p) * ‖ρ.val‖ ^ p)⁻¹ ≤ ((1 + |ρ.val.im|) ^ p)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h2
    rw [mul_inv] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / d₀) p)
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) p).ne', one_mul] at h4
    rwa [← Real.rpow_neg hnorm_pos.le, ← Real.rpow_neg (by positivity)] at h4
  calc (zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖ ^ (-p)
      ≤ (zetaZeroOrder ρ.val : ℝ) * (C * (1 + |ρ.val.im|) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)
    _ = C * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|) ^ (-p)) := by ring

end GeometricSingularityLoop
