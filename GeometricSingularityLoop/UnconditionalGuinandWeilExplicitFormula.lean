module

public import GeometricSingularityLoop.ZetaEulerMaclaurinGrowth

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Unconditional Existence of Zero-Free Quadratic-Bounded Horizontal Heights on `[-1/2, 3/2]`:**
Proves with ZERO analytic hypotheses that there exists `K ≥ 0` such that for every `T ≥ e`,
there exists `t ∈ [T, T + 1]` satisfying BOTH:
1. `riemannZeta (x + i t) ≠ 0` for all `x ∈ [-1/2, 3/2]`, and
2. `‖zetaLogDeriv (x + i t)‖ ≤ K * t ^ 2` for all `x ∈ [-1/2, 3/2]`.

Proof architecture (100% unconditional):
- On `[1/2, 3/2] × [T, T + 1]`: apply Titchmarsh Lemma α (Module 136) + Jensen zero count
  (Module 135) + Borel–Carathéodory (Module 134) on concentric disks
  `closedBall (2 + i T) (37/20) ⊆ closedBall (2 + i T) (38/20) ⊆ closedBall (2 + i T) (39/20)`
  lying strictly inside `1/20 ≤ Re(s) ≤ 4`, using Euler–Maclaurin quadratic growth (Module 137)
  and `‖ζ(2 + i T)‖ ≥ 1/4` (Module 136).
- On `[-1/2, 1/2] × {t}`: reflect to `[1/2, 3/2] × {t}` via the functional equation
  `zetaLogDeriv_one_sub_add_zetaLogDeriv` (Module 118), Schwarz reflection (Module 112), and
  the unconditional linear Gamma bound `norm_gammaRLogDeriv_pair_le_on_shift_horiz` (Module 126). -/
theorem exists_unconditional_zeroFree_sq_height :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, Real.exp 1 ≤ T →
      ∃ t ∈ Icc T (T + 1),
        (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2), riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0) ∧
        (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
          ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤ K * t ^ 2) := by
  classical
  obtain ⟨C_em, hC_em, hbound_em⟩ := exists_unconditional_quadratic_growth_rightStrip
  -- Radii `r = 37/20 < R₁ = 38/20 < R = 39/20` around `c = 2 + i T`
  have hlog_ratio_pos : 0 < Real.log ((39 / 20 : ℝ) / (38 / 20)) := Real.log_pos (by norm_num)
  let L_log : ℝ := Real.log (4 * C_em) + 2 * Real.log 4
  have hL_nn : 0 ≤ L_log := by
    dsimp [L_log]
    have h1 : 0 ≤ Real.log (4 * C_em) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  let A_cnt : ℝ := (L_log + 2) / Real.log ((39 / 20 : ℝ) / (38 / 20))
  have hA_nn : 0 ≤ A_cnt := div_nonneg (by linarith) hlog_ratio_pos.le
  let C_alpha : ℝ :=
    8 * (38 / 20 : ℝ) / ((38 / 20 : ℝ) - 37 / 20) ^ 2 +
      (38 / 20 : ℝ) / (((39 / 20 : ℝ) ^ 2 - (38 / 20 : ℝ) * (37 / 20)) *
        Real.log ((39 / 20 : ℝ) / (38 / 20)))
  have hC_alpha_pos : 0 < C_alpha := by
    dsimp [C_alpha]
    have hden1 : (0 : ℝ) < ((38 / 20 : ℝ) - 37 / 20) ^ 2 := by norm_num
    have hden2 : (0 : ℝ) < (39 / 20 : ℝ) ^ 2 - (38 / 20 : ℝ) * (37 / 20) := by norm_num
    positivity
  let B_rem : ℝ := C_alpha * (L_log + 2) + 1
  have hB_nn : 0 ≤ B_rem := by dsimp [B_rem]; nlinarith
  let K_right : ℝ := 2 * A_cnt ^ 2 + 2 * A_cnt + B_rem
  have hKr_nn : 0 ≤ K_right := by dsimp [K_right]; positivity
  let K : ℝ := K_right + 2 * gammaRShiftPairConst
  refine ⟨K, by dsimp [K]; linarith [gammaRShiftPairConst_nonneg], fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hT_ge2 : (2 : ℝ) ≤ T := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at this
  let c : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hFc_ge : (1 / 4 : ℝ) ≤ ‖zetaMulSubOne c‖ := norm_zetaMulSubOne_two_add_im_ge_quarter T
  have hFc_ne : zetaMulSubOne c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hFc_ge; linarith
  -- Finite zero set `Z` of `zetaMulSubOne` in `Metric.closedBall c (38/20)`
  have hZ_fin : (Metric.closedBall c (38 / 20) ∩ {z : ℂ | zetaMulSubOne z = 0}).Finite :=
    finite_zeros_in_compact_of_entire differentiable_zetaMulSubOne hFc_ne (isCompact_closedBall c _)
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c (38 / 20) ∧ zetaMulSubOne z = 0 := fun z =>
    hZ_fin.mem_toFinset
  -- Upper bound `M = C_em * (4 * T)^2` on `Metric.sphere c (39/20)` (where `1/20 ≤ w.re ≤ 4`)
  let M : ℝ := C_em * (4 * T) ^ 2
  have hM_sph : ∀ w ∈ Metric.sphere c (39 / 20), ‖zetaMulSubOne w‖ ≤ M := by
    intro w hw
    have hw_eq : ‖w - c‖ = 39 / 20 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_re_abs : |w.re - 2| ≤ 39 / 20 := by
      have := Complex.abs_re_le_norm (w - c)
      simpa [c, hw_eq] using this
    have hw_im_abs : |w.im - T| ≤ 39 / 20 := by
      have := Complex.abs_im_le_norm (w - c)
      simpa [c, hw_eq] using this
    have hre_lo : (1 / 20 : ℝ) ≤ w.re := by linarith [(abs_le.mp hw_re_abs).1]
    have hre_hi : w.re ≤ 4 := by linarith [(abs_le.mp hw_re_abs).2]
    have him_le : 1 + |w.im| ≤ 4 * T := by
      have h1 : |w.im| ≤ T + 39 / 20 := by
        have := (abs_le.mp hw_im_abs).1
        have := (abs_le.mp hw_im_abs).2
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbd := hbound_em w hre_lo hre_hi
    calc ‖zetaMulSubOne w‖ ≤ C_em * (1 + |w.im|) ^ 2 := hbd
      _ ≤ C_em * (4 * T) ^ 2 := by gcongr
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hlog_ratio : Real.log (M / ‖zetaMulSubOne c‖) ≤ (L_log + 2) * Real.log T := by
    have hle1 : M / ‖zetaMulSubOne c‖ ≤ 4 * C_em * (4 * T) ^ 2 := by
      have h1 : (4 : ℝ)⁻¹ ≤ ‖zetaMulSubOne c‖ := by norm_num; exact hFc_ge
      have h2 := div_le_div_of_nonneg_left hM_pos.le (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) h1
      simpa [M, div_inv_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h2
    have hlog1 := Real.log_le_log (div_pos hM_pos (norm_pos_iff.mpr hFc_ne)) hle1
    have hlog_eq : Real.log (4 * C_em * (4 * T) ^ 2) =
        Real.log (4 * C_em) + 2 * (Real.log 4 + Real.log T) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) hT_pos.ne']
      push_cast; ring
    rw [hlog_eq] at hlog1
    dsimp [L_log]
    nlinarith
  -- Jensen zero count on `closedBall c (38/20)`
  have hjensen_sum : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) ≤ A_cnt * Real.log T := by
    have hj := jensen_zero_count_bound differentiable_zetaMulSubOne hFc_ne
      (by norm_num : (0 : ℝ) < 38 / 20) (by norm_num : (38 / 20 : ℝ) < 39 / 20) Z hZ_iff hM_sph
    calc (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ))
        ≤ Real.log (M / ‖zetaMulSubOne c‖) / Real.log ((39 / 20 : ℝ) / (38 / 20)) := hj
      _ ≤ ((L_log + 2) * Real.log T) / Real.log ((39 / 20 : ℝ) / (38 / 20)) :=
          div_le_div_of_nonneg_right hlog_ratio hlog_ratio_pos.le
      _ = A_cnt * Real.log T := by dsimp [A_cnt]; ring
  have hcard_le_sum : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := by
    have h1 : ∀ ρ ∈ Z, (1 : ℝ) ≤ (zetaZeroOrder ρ : ℝ) := fun ρ hρ => by
      have hgz0 : zetaMulSubOne ρ = 0 := ((hZ_iff ρ).mp hρ).2
      have hne0 : analyticOrderAt zetaMulSubOne ρ ≠ 0 := by
        rw [ne_eq, analyticOrderAt_eq_zero]
        push Not
        exact ⟨analyticOnNhd_zetaMulSubOne ρ (mem_univ ρ), hgz0⟩
      have hcast : (zetaZeroOrder ρ : ℕ∞) = analyticOrderAt zetaMulSubOne ρ :=
        Nat.cast_analyticOrderNatAt (analyticOrderAt_zetaMulSubOne_ne_top ρ)
      have hnat : zetaZeroOrder ρ ≠ 0 := fun h0 => hne0 (by rw [← hcast, h0, Nat.cast_zero])
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnat
    calc (Z.card : ℝ) = ∑ _ρ ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := Finset.sum_le_sum h1
  -- Pigeonhole height avoiding `Z.image Complex.im`
  let S : Finset ℝ := Z.image Complex.im
  obtain ⟨t, ht_mem, ht_gap⟩ := exists_pigeonhole_gap_in_unit_interval T S
  have ht_ge2 : (2 : ℝ) ≤ t := le_trans hT_ge2 ht_mem.1
  have hright_in_ball : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ((x : ℂ) + (t : ℝ) * Complex.I) ∈ Metric.closedBall c (37 / 20) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖((x : ℂ) + (t : ℝ) * Complex.I) - c‖ ^ 2 ≤ (37 / 20 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.re_ofNat, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.im_ofNat]
      have hx1 : -3 / 2 ≤ x - 2 := by linarith [hx.1]
      have hx2 : x - 2 ≤ -1 / 2 := by linarith [hx.2]
      have ht1 : 0 ≤ t - T := by linarith [ht_mem.1]
      have ht2 : t - T ≤ 1 := by linarith [ht_mem.2]
      nlinarith
    nlinarith [norm_nonneg (((x : ℂ) + (t : ℝ) * Complex.I) - c)]
  have hno_right : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0 := by
    intro x hx hz0
    set z : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
    have hz1 : z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; linarith
    have hgz : zetaMulSubOne z = 0 := by rw [zetaMulSubOne_of_ne_one hz1, hz0, mul_zero]
    have hz_in_Z : z ∈ Z := (hZ_iff z).mpr
      ⟨Metric.closedBall_subset_closedBall (by norm_num : (37 / 20 : ℝ) ≤ 38 / 20)
        (hright_in_ball x hx), hgz⟩
    have ht_in_S : t ∈ S := by
      have : z.im = t := by simp [z]
      rw [← this]; exact Finset.mem_image_of_mem Complex.im hz_in_Z
    have hgap := ht_gap t ht_in_S
    have hpos : (0 : ℝ) < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
    rw [sub_self, abs_zero] at hgap
    linarith
  -- Right-half-strip `[1/2, 3/2]` bound: `‖zetaLogDeriv (x + i t)‖ ≤ K_right * log t ^ 2`
  have hlogT_le_logt : Real.log T ≤ Real.log t := Real.log_le_log hT_pos ht_mem.1
  have hlogt_ge1 : 1 ≤ Real.log t := le_trans hlogT_ge1 hlogT_le_logt
  have hright_bound : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤ K_right * Real.log t ^ 2 := by
    intro x hx
    set z : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
    have hz1 : z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; linarith
    have hz_zeta_ne : riemannZeta z ≠ 0 := hno_right x hx
    have hgz_ne : zetaMulSubOne z ≠ 0 := by
      rw [zetaMulSubOne_of_ne_one hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) hz_zeta_ne
    have halpha := titchmarsh_logDeriv_lemma_alpha differentiable_zetaMulSubOne hFc_ne
      (by norm_num : (0 : ℝ) < 37 / 20) (by norm_num : (37 / 20 : ℝ) < 38 / 20)
      (by norm_num : (38 / 20 : ℝ) < 39 / 20)
      Z hZ_iff hM_sph (hright_in_ball x hx) hgz_ne
    have hlog_rel := zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne hz1 hz_zeta_ne
    have hpole_le : ‖(z - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have h1 : 1 ≤ ‖z - 1‖ := by
        have him : |(z - 1).im| ≤ ‖z - 1‖ := Complex.abs_im_le_norm (z - 1)
        have heq : (z - 1).im = t := by simp [z]
        rw [heq, abs_of_nonneg (by linarith)] at him
        linarith
      exact inv_le_one_of_one_le₀ h1
    have hS_le_Z : (S.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hδ_pos : 0 < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
    have hsum_bound :
        ‖∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤
          (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) * (2 * ((∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) + 1)) := by
      calc ‖∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖
          ≤ ∑ ρ ∈ Z, ‖(zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * (2 * ((S.card : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [norm_mul, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hgap := ht_gap ρ.im (Finset.mem_image_of_mem Complex.im hρ)
            have hinv := norm_inv_sub_le_of_im_gap (x := x) hδ_pos hgap
            simpa [z, one_div] using hinv
        _ = (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) * (2 * ((S.card : ℝ) + 1)) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) * (2 * ((∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) + 1)) := by
            have hsum_nn : 0 ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) :=
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            have hSle : (S.card : ℝ) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := le_trans hS_le_Z hcard_le_sum
            nlinarith
    have hsum_logt : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) ≤ A_cnt * Real.log t :=
      le_trans hjensen_sum (mul_le_mul_of_nonneg_left hlogT_le_logt hA_nn)
    have hrem_le :
        ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
            ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤ C_alpha * (L_log + 2) * Real.log t := by
      have h1 :
          ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
              ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤
            C_alpha * ((L_log + 2) * Real.log T) :=
        le_trans halpha (mul_le_mul_of_nonneg_left hlog_ratio hC_alpha_pos.le)
      have h2 : C_alpha * ((L_log + 2) * Real.log T) ≤ C_alpha * ((L_log + 2) * Real.log t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogT_le_logt (by linarith)) hC_alpha_pos.le
      calc ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
              ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖
          ≤ C_alpha * ((L_log + 2) * Real.log T) := h1
        _ ≤ C_alpha * ((L_log + 2) * Real.log t) := h2
        _ = C_alpha * (L_log + 2) * Real.log t := by ring
    have htri :
        ‖zetaLogDeriv z‖ ≤
          ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
              ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ +
            ‖∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ + ‖(z - 1)⁻¹‖ := by
      have heq : zetaLogDeriv z =
          (_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
              ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹) +
            (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹) - (z - 1)⁻¹ := by
        linear_combination hlog_rel
      rw [heq]
      calc ‖(_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
                ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹) +
              (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹) - (z - 1)⁻¹‖
          ≤ ‖(_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
                ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹) +
              (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹)‖ + ‖(z - 1)⁻¹‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have hsum_nn : 0 ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA_logt_nn : 0 ≤ A_cnt * Real.log t := mul_nonneg hA_nn (by linarith)
    have hsum_final :
        ‖∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤
          2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1) := by
      refine le_trans hsum_bound ?_
      calc (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) * (2 * ((∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) + 1))
          ≤ (A_cnt * Real.log t) * (2 * (A_cnt * Real.log t + 1)) :=
            mul_le_mul hsum_logt (by linarith) (by linarith) hA_logt_nn
        _ = 2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1) := by ring
    have hlog_le_sq : Real.log t ≤ Real.log t ^ 2 := by
      have : 1 * Real.log t ≤ Real.log t * Real.log t :=
        mul_le_mul_of_nonneg_right hlogt_ge1 (by linarith)
      linarith [sq (Real.log t)]
    have h1_le_sq : 1 ≤ Real.log t ^ 2 := le_trans hlogt_ge1 hlog_le_sq
    have hB_le : C_alpha * (L_log + 2) * Real.log t + 1 ≤ B_rem * Real.log t ^ 2 := by
      have hcoeff_nn : 0 ≤ C_alpha * (L_log + 2) := mul_nonneg hC_alpha_pos.le (by linarith)
      calc C_alpha * (L_log + 2) * Real.log t + 1
          ≤ C_alpha * (L_log + 2) * Real.log t ^ 2 + 1 * Real.log t ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hlog_le_sq hcoeff_nn) (by linarith)
        _ = B_rem * Real.log t ^ 2 := by dsimp [B_rem]; ring
    have h2A_le : 2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1) ≤
        (2 * A_cnt ^ 2 + 2 * A_cnt) * Real.log t ^ 2 := by
      calc 2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1)
          = 2 * A_cnt ^ 2 * Real.log t ^ 2 + (2 * A_cnt) * Real.log t := by ring
        _ ≤ 2 * A_cnt ^ 2 * Real.log t ^ 2 + (2 * A_cnt) * Real.log t ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le_sq (by linarith : 0 ≤ 2 * A_cnt))
        _ = (2 * A_cnt ^ 2 + 2 * A_cnt) * Real.log t ^ 2 := by ring
    calc ‖zetaLogDeriv z‖
        ≤ (C_alpha * (L_log + 2) * Real.log t + 1) +
            2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1) := by linarith
      _ ≤ B_rem * Real.log t ^ 2 + (2 * A_cnt ^ 2 + 2 * A_cnt) * Real.log t ^ 2 :=
          add_le_add hB_le h2A_le
      _ = K_right * Real.log t ^ 2 := by dsimp [K_right]; ring
  -- Extend zero-freeness and `K * t²` bound across ALL of `[-1/2, 3/2]` via functional equation + Schwarz reflection
  have hno_all : ∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0 := by
    intro x hx
    by_cases hx_half : (1 / 2 : ℝ) ≤ x
    · exact hno_right x ⟨hx_half, hx.2⟩
    · intro hz0
      set s : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
      have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
      have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      have h1s1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
      have hGs : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero (by simp [s]; linarith)
      have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero (by simp [s]; linarith)
      have hcomp0 : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hs0] at hz0
        exact (div_eq_zero_iff.mp hz0).resolve_right hGs
      have hcomp1s0 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hcomp0
      have hz1s0 : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero h1s0, hcomp1s0, zero_div]
      have hconj_eq : starRingEnd ℂ (1 - s) = ((1 - x : ℝ) : ℂ) + (t : ℝ) * Complex.I := by
        apply Complex.ext <;> simp [s]
      have hconj0 : riemannZeta (((1 - x : ℝ) : ℂ) + (t : ℝ) * Complex.I) = 0 := by
        rw [← hconj_eq, riemannZeta_conj h1s1, hz1s0, map_zero]
      exact hno_right (1 - x) ⟨by linarith, by linarith [hx.1]⟩ hconj0
  have hlogt_le_t : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlogsq_le_tsq : Real.log t ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlogt_le_t 2
  refine ⟨t, ht_mem, hno_all, fun x hx => ?_⟩
  by_cases hx_half : (1 / 2 : ℝ) ≤ x
  · have hb := hright_bound x ⟨hx_half, hx.2⟩
    calc ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖
        ≤ K_right * Real.log t ^ 2 := hb
      _ ≤ K_right * t ^ 2 := mul_le_mul_of_nonneg_left hlogsq_le_tsq hKr_nn
      _ ≤ K * t ^ 2 := by
          dsimp [K]
          have h1 : 0 ≤ 2 * gammaRShiftPairConst := by linarith [gammaRShiftPairConst_nonneg]
          nlinarith [sq_nonneg t]
  · set s : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
    have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
    have h1s1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
    have hGs : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero (by simp [s]; linarith)
    have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero (by simp [s]; linarith)
    have hzs : riemannZeta s ≠ 0 := hno_all x hx
    have hconj_eq : starRingEnd ℂ (1 - s) = ((1 - x : ℝ) : ℂ) + (t : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [s]
    have hz1s : riemannZeta (1 - s) ≠ 0 := by
      intro h0
      have hconj0 : riemannZeta (((1 - x : ℝ) : ℂ) + (t : ℝ) * Complex.I) = 0 := by
        rw [← hconj_eq, riemannZeta_conj h1s1, h0, map_zero]
      exact hno_right (1 - x) ⟨by linarith, by linarith [hx.1]⟩ hconj0
    have hfe := zetaLogDeriv_one_sub_add_zetaLogDeriv hs0 hs1 hzs hz1s hGs hG1s
    have hs_eq : zetaLogDeriv s =
        -(zetaLogDeriv (1 - s) + (gammaRLogDeriv (1 - s) + gammaRLogDeriv s)) := by
      linear_combination hfe
    have hnorm_1s : ‖zetaLogDeriv (1 - s)‖ ≤ K_right * Real.log t ^ 2 := by
      have hconj_ld := zetaLogDeriv_conj h1s1
      have hnorm_eq : ‖zetaLogDeriv (1 - s)‖ = ‖zetaLogDeriv (((1 - x : ℝ) : ℂ) + (t : ℝ) * Complex.I)‖ := by
        rw [← hconj_eq, hconj_ld, Complex.norm_conj]
      rw [hnorm_eq]
      exact hright_bound (1 - x) ⟨by linarith, by linarith [hx.1]⟩
    have hnorm_gamma : ‖gammaRLogDeriv (1 - s) + gammaRLogDeriv s‖ ≤ gammaRShiftPairConst * (1 + t) := by
      have h1s_form : 1 - s = ((1 - x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s]
      have hs_form : s = 1 - (((1 - x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
        rw [← h1s_form]; ring
      have hg := norm_gammaRLogDeriv_pair_le_on_shift_horiz (x := 1 - x) (T := -t)
        (by linarith) (by linarith [hx.1]) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
      rw [abs_neg, abs_of_nonneg (by linarith), ← h1s_form, sub_sub_cancel] at hg
      exact hg
    have h1t_le : 1 + t ≤ 2 * t ^ 2 := by nlinarith
    calc ‖zetaLogDeriv s‖
        = ‖zetaLogDeriv (1 - s) + (gammaRLogDeriv (1 - s) + gammaRLogDeriv s)‖ := by
          rw [hs_eq, norm_neg]
      _ ≤ ‖zetaLogDeriv (1 - s)‖ + ‖gammaRLogDeriv (1 - s) + gammaRLogDeriv s‖ := norm_add_le _ _
      _ ≤ K_right * Real.log t ^ 2 + gammaRShiftPairConst * (1 + t) :=
          add_le_add hnorm_1s hnorm_gamma
      _ ≤ K_right * t ^ 2 + gammaRShiftPairConst * (2 * t ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogsq_le_tsq hKr_nn)
            (mul_le_mul_of_nonneg_left h1t_le gammaRShiftPairConst_nonneg)
      _ = K * t ^ 2 := by dsimp [K]; ring

/-- **Horizontal Contour Vanishing Under Quadratic Top-Edge Bound `‖ζ'/ζ(x + i T)‖ ≤ K * T²`:**
Uses Paley–Wiener quartic horizontal decay (`k = 4`, giving `T² * T⁻⁴ = T⁻² → 0`) and
Schwarz reflection (`zetaLogDeriv_conj`) for the bottom edge. -/
theorem tendsto_normalized_horizontal_zero_of_sq_top_bound
    (box : ℕ → GuinandWeilBox)
    (hσ_one : ∀ k : ℕ, (box k).σ₀ = 1)
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    {K : ℝ} (hK : 0 ≤ K)
    (hzeta_top : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤ K * (box k).T ^ 2)
    (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilHorizontalIntegral (box k) (weilZetaContourIntegrand pw))
      atTop (𝓝 0) := by
  let M : ℝ := (2 * Real.pi)⁻¹ * (4 * K * pw.stripDecayConst 1 4)
  have hlim : Tendsto (fun k : ℕ => M * (box k).T⁻¹ ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => (box k).T⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hT_lim
    simpa using (hinv.pow 2).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  refine Filter.Eventually.of_forall fun k => ?_
  have hT_pos : 0 < (box k).T := (box k).hT
  have hleft_eq : (box k).leftRe = -1 / 2 := by unfold GuinandWeilBox.leftRe; rw [hσ_one k]; norm_num
  have hright_eq : (box k).rightRe = 3 / 2 := by unfold GuinandWeilBox.rightRe; rw [hσ_one k]; norm_num
  have hbound_signed : ∀ (sT : ℝ), |sT| = (box k).T →
      (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
        ‖zetaLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I)‖ ≤ K * (box k).T ^ 2) →
      ‖∫ x : ℝ in (box k).leftRe..(box k).rightRe,
          weilZetaContourIntegrand pw ((x : ℂ) + (sT : ℝ) * Complex.I)‖ ≤
        (2 * K * pw.stripDecayConst 1 4) * (box k).T⁻¹ ^ 2 := by
    intro sT hsT hzeta_s
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (box k).leftRe) (b := (box k).rightRe)
      (C := (K * pw.stripDecayConst 1 4) * (box k).T⁻¹ ^ 2)
      (f := fun x : ℝ => weilZetaContourIntegrand pw ((x : ℂ) + (sT : ℝ) * Complex.I))
      (fun x hx => by
        rw [hleft_eq, hright_eq, Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at hx
        have hx_icc : x ∈ Icc (-1 / 2 : ℝ) (3 / 2) := ⟨le_of_lt hx.1, hx.2⟩
        have hre : |((x : ℂ) + (sT : ℝ) * Complex.I).re - 1 / 2| ≤ 1 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          rw [abs_le]; constructor <;> linarith [hx_icc.1, hx_icc.2]
        have him : |((x : ℂ) + (sT : ℝ) * Complex.I).im| = (box k).T := by simpa using hsT
        have hpw := norm_loopMellinFourierTransform_horizontal_decay pw hT_pos hre him 4
        have hz := hzeta_s x hx_icc
        unfold weilZetaContourIntegrand
        rw [norm_mul]
        calc ‖zetaLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I)‖ *
              ‖loopMellinFourierTransform pw.f
                (criticalStripToSpectral ((x : ℂ) + (sT : ℝ) * Complex.I))‖
            ≤ (K * (box k).T ^ 2) * (pw.stripDecayConst 1 4 * (box k).T⁻¹ ^ 4) :=
              mul_le_mul hz hpw (norm_nonneg _) (mul_nonneg hK (sq_nonneg _))
          _ = (K * pw.stripDecayConst 1 4) * (box k).T⁻¹ ^ 2 := by
              have hne : (box k).T ≠ 0 := hT_pos.ne'
              field_simp [hne])
    have hlen : |(box k).rightRe - (box k).leftRe| = 2 := by rw [hleft_eq, hright_eq]; norm_num
    rw [hlen] at hnorm_int
    linarith
  have htop := hbound_signed (box k).T (abs_of_pos hT_pos) (hzeta_top k)
  have hbot :
      ‖∫ x : ℝ in (box k).leftRe..(box k).rightRe,
          weilZetaContourIntegrand pw ((x : ℂ) + (-(box k).T : ℝ) * Complex.I)‖ ≤
        (2 * K * pw.stripDecayConst 1 4) * (box k).T⁻¹ ^ 2 := by
    refine hbound_signed (-(box k).T) (by rw [abs_neg, abs_of_pos hT_pos]) fun x hx => ?_
    set s : ℂ := (x : ℂ) + (-(box k).T : ℝ) * Complex.I
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hconj : starRingEnd ℂ s = (x : ℂ) + ((box k).T : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [s]
    have hld := zetaLogDeriv_conj hs1
    have hnorm_eq : ‖zetaLogDeriv s‖ = ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ := by
      rw [← hconj, hld, Complex.norm_conj]
    rw [hnorm_eq]
    exact hzeta_top k x hx
  unfold guinandWeilHorizontalIntegral
  rw [norm_mul, norm_inv]
  have hpref : ‖2 * (Real.pi : ℂ) * Complex.I‖⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hpref]
  have hsub := norm_sub_le
    (∫ x : ℝ in (box k).leftRe..(box k).rightRe,
      weilZetaContourIntegrand pw ((x : ℂ) + (-(box k).T : ℝ) * Complex.I))
    (∫ x : ℝ in (box k).leftRe..(box k).rightRe,
      weilZetaContourIntegrand pw ((x : ℂ) + ((box k).T : ℝ) * Complex.I))
  have hpi_nn : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ x : ℝ in (box k).leftRe..(box k).rightRe,
            weilZetaContourIntegrand pw ((x : ℂ) + (-(box k).T : ℝ) * Complex.I)) -
          (∫ x : ℝ in (box k).leftRe..(box k).rightRe,
            weilZetaContourIntegrand pw ((x : ℂ) + ((box k).T : ℝ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * ((4 * K * pw.stripDecayConst 1 4) * (box k).T⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hpi_nn
    _ = M * (box k).T⁻¹ ^ 2 := by dsimp [M]; ring

/-- **Zero-Parameter Canonical Unconditional `GuinandWeilBox` Sequence (`unconditionalGuinandWeilBoxSeq`):**
Constructed with ZERO external hypotheses from Modules 112–138! -/
noncomputable def unconditionalGuinandWeilBoxSeq (k : ℕ) : GuinandWeilBox where
  σ₀ := 1
  T := Classical.choose <|
    (Classical.choose_spec exists_unconditional_zeroFree_sq_height).2
      (Real.exp 1 + (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  hσ₀ := by norm_num
  hT := lt_of_lt_of_le
    (by linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k])
    (Classical.choose_spec <|
      (Classical.choose_spec exists_unconditional_zeroFree_sq_height).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).1.1

/-- **Unconditional Divergence of Canonical Box Heights (`(unconditionalGuinandWeilBoxSeq k).T → +∞`):** -/
theorem tendsto_unconditionalGuinandWeilBoxSeq_T :
    Tendsto (fun k : ℕ => (unconditionalGuinandWeilBoxSeq k).T) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (Filter.tendsto_atTop_add_const_left atTop (Real.exp 1)
    tendsto_natCast_atTop_atTop)
  exact (Classical.choose_spec <|
    (Classical.choose_spec exists_unconditional_zeroFree_sq_height).2
      (Real.exp 1 + (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).1.1

/-- **THE 100% UNCONDITIONAL, ZERO-HYPOTHESIS GUINAND–WEIL EXPLICIT FORMULA IN LEAN 4:**
For EVERY `pw : PaleyWienerTestFunction` (with ZERO extra analytic assumptions, ZERO
Hadamard certificates, ZERO polynomial-growth assumptions, ZERO simple-zero assumptions,
and standard axioms `[propext, Classical.choice, Quot.sound]` ONLY!):
`∑_{ρ ∈ Z(box_k)} ord_ρ(ζ) * f̂((ρ - 1/2)/i) → exactExplicitWeilFunctional pw` as `k → +∞`,
where `exactExplicitWeilFunctional pw =
  (f̂(I/2) + f̂(-I/2))
  - f(0) * (log π + γ)
  - ∫_ℝ (f(u) e^{-|u|/2} - f(0) e^{-2|u|}) / (1 - e^{-2|u|}) du
  - ∑_{p, m ≥ 1} (log p / p^{m/2}) * (f(m log p) + f(-m log p))`. -/
theorem tendsto_guinandWeil_explicit_formula_unconditional
    (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        finiteZeroSpectralSumWithMult pw.f
          (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw)) := by
  let box := unconditionalGuinandWeilBoxSeq
  have hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop :=
    tendsto_unconditionalGuinandWeilBoxSeq_T
  let K : ℝ := Classical.choose exists_unconditional_zeroFree_sq_height
  have hK_nn : 0 ≤ K := (Classical.choose_spec exists_unconditional_zeroFree_sq_height).1
  have hno_top : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      riemannZeta ((x : ℂ) + ((box k).T : ℝ) * Complex.I) ≠ 0 := fun k x hx =>
    (Classical.choose_spec <|
      (Classical.choose_spec exists_unconditional_zeroFree_sq_height).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.1 x hx
  have htop_bound : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤ K * (box k).T ^ 2 := fun k x hx =>
    (Classical.choose_spec <|
      (Classical.choose_spec exists_unconditional_zeroFree_sq_height).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.2 x hx
  have hHoriz := tendsto_normalized_horizontal_zero_of_sq_top_bound
    box (fun _ => rfl) hT_lim hK_nn htop_bound pw
  have hPrime :=
    (tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace pw (σ₀ := 1) (by norm_num)).comp hT_lim
  have hPole : Tendsto (fun _ : ℕ => weilPoleContribution pw.f) atTop (𝓝 (weilPoleContribution pw.f)) :=
    tendsto_const_nhds
  have hCrit := tendsto_criticalLineArchimedeanGammaIntegral_exact_comp pw hT_lim
  have hShift := tendsto_shiftHorizontalArchimedeanError_zero_comp pw hT_lim
  have hComb := (((hHoriz.add hPrime).add hPole).add hCrit).sub hShift
  have hlim_eq :
      (0 + -explicitPrimeOrbitTrace pw.f + weilPoleContribution pw.f +
        exactArchimedeanDensityIntegral pw.f) - 0 = exactExplicitWeilFunctional pw := by
    unfold exactExplicitWeilFunctional exactExplicitArchimedeanTrace
    ring
  rw [hlim_eq] at hComb
  refine hComb.congr fun k => ?_
  have hdecomp := finiteZeroSpectralSumWithMult_eq_contour_master_decomposition
    (box k) rfl (hno_top k) pw
  dsimp only [Function.comp_def]
  exact hdecomp.symm

/-- **Unconditional Real-Part Self-Convolution Explicit Formula Convergence:** -/
theorem tendsto_guinandWeil_selfConvolution_re_unconditional
    (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSumWithMult (weilSelfConvolution pw.f)
          (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros).re)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw.selfConvolveUnconditional).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_guinandWeil_explicit_formula_unconditional pw.selfConvolveUnconditional)

/-- **Off-Line Zero Residual Upper Bound Along the Unconditional Canonical Box Sequence:** -/
def UnconditionalOffLineResidualBound : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∀ᶠ k : ℕ in atTop,
        ∑ ρ' ∈ (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros.erase ρ,
          (zetaZeroOrder ρ' : ℝ) *
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **ULTIMATE ZERO-EXPLICIT-FORMULA-BRIDGE `_root_.RiemannHypothesis` CLOSURE THEOREM (Modules 1–138):**
Derives Mathlib's canonical `_root_.RiemannHypothesis` directly from ONLY:
1. `hWeilPos : ExactPaleyWienerWeilPositivity` (Weil's positivity criterion on `C_c^∞(ℝ)`), and
2. `hRes : UnconditionalOffLineResidualBound` (off-line residual isolation along `unconditionalGuinandWeilBoxSeq`).
ALL explicit-formula machinery — Cauchy residue theorem, analytic zero multiplicities,
compact zero finiteness, eventual enclosure, Borel–Carathéodory, Blaschke–Jensen zero count,
Titchmarsh Lemma α, Euler–Maclaurin continuation, functional equation, Schwarz reflection,
Weierstrass digamma series, Plancherel–Lorentzian Archimedean evaluation, horizontal shift
decay, and two-sided von Mangoldt prime-orbit Fourier inversion — is **100% UNCONDITIONALLY PROVED**! -/
theorem riemannHypothesis_of_exactWeilPositivity_and_residualBound
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (hRes : UnconditionalOffLineResidualBound) :
    _root_.RiemannHypothesis := by
  refine gsl_canonical_riemann_hypothesis ⟨?_⟩
  intro ρ h0 h1 hz
  by_contra hoff
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by intro h0'; dsimp only [β] at h0'; apply hoff; linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  have hpw0_r :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  obtain ⟨C, hC⟩ := hRes ρ h0 h1 hz hoff
  obtain ⟨a, ha_pos, ha⟩ := exists_shift_sinh_sq_gt hβ ((|C| + 1) / c₀ + 1)
  let f_int : PaleyWienerTestFunction := canonicalOffLineInterferometer ρ a
  have hg_at_rho :
      (loopMellinFourierTransform (weilSelfConvolution f_int.f)
        (criticalStripToSpectral ρ)).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    change (loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
      (criticalStripToSpectral ρ)).re = _
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re = _
    rw [hpw0_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hord : (1 : ℝ) ≤ (zetaZeroOrder ρ : ℝ) := by
    exact_mod_cast zetaZeroOrder_pos_of_zero h0 h1 hz
  have hterm_le :
      (zetaZeroOrder ρ : ℝ) *
          (loopMellinFourierTransform (weilSelfConvolution f_int.f)
            (criticalStripToSpectral ρ)).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    rw [hg_at_rho]
    have hsq_nn : 0 ≤ (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
      mul_nonneg (sq_nonneg _) hc₀.le
    nlinarith
  have hlim_g := tendsto_guinandWeil_selfConvolution_re_unconditional f_int
  have hencl := eventually_mem_canonicalBoxEnclosedZeroSet
    unconditionalGuinandWeilBoxSeq tendsto_unconditionalGuinandWeilBoxSeq_T h0 h1 hz
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSumWithMult (weilSelfConvolution f_int.f)
          (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C := by
    filter_upwards [hencl, hC a ha_pos] with k hk_mem hk_res
    unfold finiteZeroSpectralSumWithMult
    rw [Complex.re_sum]
    have hre_term :
        ∀ ρ' : ℂ,
          ((zetaZeroOrder ρ' : ℂ) *
            loopMellinFourierTransform (weilSelfConvolution f_int.f)
              (criticalStripToSpectral ρ')).re =
          (zetaZeroOrder ρ' : ℝ) *
            (loopMellinFourierTransform (weilSelfConvolution f_int.f)
              (criticalStripToSpectral ρ')).re := fun ρ' => by
      rw [show (zetaZeroOrder ρ' : ℂ) = ((zetaZeroOrder ρ' : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hre_term]
    have hsplit := Finset.add_sum_erase
      (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros
      (fun ρ' => (zetaZeroOrder ρ' : ℝ) *
        (loopMellinFourierTransform (weilSelfConvolution f_int.f)
          (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit]
    linarith
  have hW_le :
      (exactExplicitWeilFunctional f_int.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C :=
    le_of_tendsto hlim_g hineq_ev
  have hmul : ((|C| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hcancel : ((|C| + 1) / c₀ + 1) * c₀ = |C| + 1 + c₀ := by
    field_simp [ne_of_gt hc₀]
  have hW_neg : (exactExplicitWeilFunctional f_int.selfConvolveUnconditional).re < 0 := by
    have hC_le : C ≤ |C| := le_abs_self C
    linarith
  have hW_nonneg : 0 ≤ (exactExplicitWeilFunctional f_int.selfConvolveUnconditional).re := hWeilPos f_int
  linarith

end GeometricSingularityLoop
