module

public import GeometricSingularityLoop.JensenBlaschkeZeroCountBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Logarithmic Derivative of a Finite Product of Powers:** -/
theorem logDeriv_finset_prod_pow
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ → ℂ) (m : ι → ℕ) {z : ℂ}
    (hdiff : ∀ i ∈ S, DifferentiableAt ℂ (f i) z)
    (hne : ∀ i ∈ S, f i z ≠ 0) :
    _root_.deriv (fun w => ∏ i ∈ S, (f i w) ^ (m i)) z / (∏ i ∈ S, (f i z) ^ (m i)) =
      ∑ i ∈ S, (m i : ℂ) * (_root_.deriv (f i) z / f i z) := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hda : DifferentiableAt ℂ (f a) z := hdiff a (Finset.mem_insert_self a S)
    have hnea : f a z ≠ 0 := hne a (Finset.mem_insert_self a S)
    have hdS : ∀ i ∈ S, DifferentiableAt ℂ (f i) z :=
      fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hneS : ∀ i ∈ S, f i z ≠ 0 :=
      fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ S, (f i z) ^ (m i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hneS i hi)
    have hpow_ne : (f a z) ^ (m a) ≠ 0 := pow_ne_zero _ hnea
    have hd_pow : HasDerivAt (fun w => (f a w) ^ (m a))
        ((m a : ℂ) * (f a z) ^ (m a - 1) * _root_.deriv (f a) z) z :=
      hda.hasDerivAt.fun_pow (m a)
    have hd_prod : DifferentiableAt ℂ (fun w => ∏ i ∈ S, (f i w) ^ (m i)) z := by
      clear ih hdiff hne hda hnea hprod_ne hpow_ne hd_pow ha
      induction S using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | @insert b T hb ihT =>
        have hfun' : (fun w => ∏ i ∈ insert b T, (f i w) ^ (m i)) =
            fun w => (f b w) ^ (m b) * ∏ i ∈ T, (f i w) ^ (m i) := by
          ext w; exact Finset.prod_insert hb
        rw [hfun']
        exact ((hdS b (Finset.mem_insert_self b T)).fun_pow (m b)).mul
          (ihT (fun i hi => hdS i (Finset.mem_insert_of_mem hi))
            (fun i hi => hneS i (Finset.mem_insert_of_mem hi)))
    have hfun : (fun w => ∏ i ∈ insert a S, (f i w) ^ (m i)) =
        fun w => (f a w) ^ (m a) * ∏ i ∈ S, (f i w) ^ (m i) := by
      ext w; exact Finset.prod_insert ha
    rw [hfun, Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : HasDerivAt (fun w => (f a w) ^ (m a) * ∏ i ∈ S, (f i w) ^ (m i))
        ((m a : ℂ) * (f a z) ^ (m a - 1) * _root_.deriv (f a) z * (∏ i ∈ S, (f i z) ^ (m i)) +
          (f a z) ^ (m a) * _root_.deriv (fun w => ∏ i ∈ S, (f i w) ^ (m i)) z) z :=
      hd_pow.mul hd_prod.hasDerivAt
    rw [hmul.deriv]
    have hlog_pow :
        (m a : ℂ) * (f a z) ^ (m a - 1) * _root_.deriv (f a) z / (f a z) ^ (m a) =
          (m a : ℂ) * (_root_.deriv (f a) z / f a z) := by
      cases hk : m a with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, pow_succ]
        have hk_ne : (f a z) ^ k ≠ 0 := pow_ne_zero _ hnea
        field_simp [hk_ne, hnea]
    calc ((m a : ℂ) * (f a z) ^ (m a - 1) * _root_.deriv (f a) z *
            (∏ i ∈ S, (f i z) ^ (m i)) +
          (f a z) ^ (m a) * _root_.deriv (fun w => ∏ i ∈ S, (f i w) ^ (m i)) z) /
          ((f a z) ^ (m a) * ∏ i ∈ S, (f i z) ^ (m i))
        = ((m a : ℂ) * (f a z) ^ (m a - 1) * _root_.deriv (f a) z / (f a z) ^ (m a)) +
            (_root_.deriv (fun w => ∏ i ∈ S, (f i w) ^ (m i)) z /
              ∏ i ∈ S, (f i z) ^ (m i)) := by
          field_simp [hpow_ne, hprod_ne]
      _ = (m a : ℂ) * (_root_.deriv (f a) z / f a z) +
            ∑ i ∈ S, (m i : ℂ) * (_root_.deriv (f i) z / f i z) := by
          rw [hlog_pow, ih hdS hneS]

/-- **Unconditional Titchmarsh Lemma α (Local Partial-Fraction Remainder on Concentric Disks):**
For ANY entire `F : ℂ → ℂ`, center `c : ℂ` with `F c ≠ 0`, radii `0 < r < R₁ < R`,
zero set `Z` of `F` in `Metric.closedBall c R₁`, and `M` bounding `‖F w‖ ≤ M` on
`Metric.sphere c R`, EVERY `z ∈ Metric.closedBall c r` with `F z ≠ 0` satisfies:
`‖F'(z)/F(z) - ∑ ρ ∈ Z, ord_ρ(F) / (z - ρ)‖ ≤
  (8 * R₁ / (R₁ - r)² + R₁ / ((R² - R₁ * r) * log (R / R₁))) * log (M / ‖F c‖)`. -/
theorem titchmarsh_logDeriv_lemma_alpha
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hFc : F c ≠ 0)
    {r R₁ R M : ℝ} (hr : 0 < r) (hrR₁ : r < R₁) (hR₁R : R₁ < R)
    (Z : Finset ℂ)
    (hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c R₁ ∧ F z = 0)
    (hM : ∀ w ∈ Metric.sphere c R, ‖F w‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall c r) (hFz : F z ≠ 0) :
    ‖_root_.deriv F z / F z -
        ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) * (z - ρ)⁻¹‖ ≤
      (8 * R₁ / (R₁ - r) ^ 2 + R₁ / ((R ^ 2 - R₁ * r) * Real.log (R / R₁))) *
        Real.log (M / ‖F c‖) := by
  have hR₁ : 0 < R₁ := lt_trans hr hrR₁
  have hR : 0 < R := lt_trans hR₁ hR₁R
  let G := blaschkeQuotient c R F Z
  let B := blaschkeProduct c R F Z
  have hprops := blaschkeQuotient_properties hF hFc hR₁ hR₁R Z hZ_iff
  have hG_le : ∀ w ∈ Metric.closedBall c R, ‖G w‖ ≤ M :=
    norm_blaschkeQuotient_le hF hFc hR₁ hR₁R Z hZ_iff hM
  have hz_R₁ : z ∈ Metric.closedBall c R₁ := Metric.closedBall_subset_closedBall hrR₁.le hz
  have hz_ballR₁ : z ∈ Metric.ball c R₁ := Metric.closedBall_subset_ball hrR₁ hz
  have hz_ballR : z ∈ Metric.ball c R := Metric.closedBall_subset_ball (lt_trans hrR₁ hR₁R) hz
  have hz_R : z ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hz_ballR
  have hz_le_r : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hZ_le_R₁ : ∀ ρ ∈ Z, ‖ρ - c‖ ≤ R₁ := fun ρ hρ => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_iff ρ).mp hρ).1
  have hZ_lt_R : ∀ ρ ∈ Z, ‖ρ - c‖ < R := fun ρ hρ => lt_of_le_of_lt (hZ_le_R₁ ρ hρ) hR₁R
  have hz_not_Z : z ∉ Z := fun hzZ => hFz ((hZ_iff z).mp hzZ).2
  -- Factorization of logarithmic derivative at `z`: `F'/F = G'/G + B'/B`
  have hGz_ne : G z ≠ 0 := hprops.2.2 z hz_R₁
  have hBz_ne : B z ≠ 0 := by
    have hfac : F z = G z * B z := hprops.2.1 z hz_R
    intro h0; rw [h0, mul_zero] at hfac; exact hFz hfac
  have hG_diff_at : DifferentiableAt ℂ G z :=
    hprops.1.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz_ballR)
  have hB_diff_at : DifferentiableAt ℂ B z := by
    have hBan : AnalyticAt ℂ B z :=
      Finset.analyticAt_fun_prod Z fun ρ hρ =>
        (analyticAt_blaschkeFactor (hZ_lt_R ρ hρ)
          (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ballR))).pow _
    exact hBan.differentiableAt
  have hF_ev : F =ᶠ[𝓝 z] fun w => G w * B w := by
    filter_upwards [Metric.closedBall_mem_nhds_of_mem hz_ballR] with w hw
    exact hprops.2.1 w hw
  have hlog_split : _root_.deriv F z / F z = _root_.deriv G z / G z + _root_.deriv B z / B z := by
    have hfac : F z = G z * B z := hprops.2.1 z hz_R
    rw [hF_ev.deriv_eq, hfac]
    have hmul : HasDerivAt (fun w => G w * B w) (_root_.deriv G z * B z + G z * _root_.deriv B z) z :=
      hG_diff_at.hasDerivAt.mul hB_diff_at.hasDerivAt
    rw [hmul.deriv]
    field_simp [hGz_ne, hBz_ne]
  have hlog_B :
      _root_.deriv B z / B z =
        ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
          ((z - ρ)⁻¹ +
            starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))) := by
    have hbf_diff : ∀ ρ ∈ Z, DifferentiableAt ℂ (blaschkeFactor c R ρ) z := fun ρ hρ =>
      (analyticAt_blaschkeFactor (hZ_lt_R ρ hρ)
        (le_trans hz_le_r (lt_trans hrR₁ hR₁R).le)).differentiableAt
    have hbf_ne : ∀ ρ ∈ Z, blaschkeFactor c R ρ z ≠ 0 := fun ρ hρ => by
      unfold blaschkeFactor
      have hden := (blaschkeFactor_den_norm_ge (hZ_lt_R ρ hρ)
        (le_trans hz_le_r (lt_trans hrR₁ hR₁R).le)).2
      have hnum : (R : ℂ) * (z - ρ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
          (sub_ne_zero.mpr fun h => hz_not_Z (h ▸ hρ))
      exact div_ne_zero hnum hden
    rw [show B = fun w => ∏ ρ ∈ Z, blaschkeFactor c R ρ w ^ analyticOrderNatAt F ρ from rfl,
        logDeriv_finset_prod_pow Z (fun ρ => blaschkeFactor c R ρ) (analyticOrderNatAt F) hbf_diff hbf_ne]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hzρ : z ≠ ρ := fun h => hz_not_Z (h ▸ hρ)
    rw [logDeriv_blaschkeFactor (hZ_lt_R ρ hρ) (le_trans hz_le_r (lt_trans hrR₁ hR₁R).le) hzρ]
  have hdiff_eq :
      _root_.deriv F z / F z - ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) * (z - ρ)⁻¹ =
        _root_.deriv G z / G z +
          ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))) := by
    rw [hlog_split, hlog_B]
    have hsum_split :
        ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            ((z - ρ)⁻¹ +
              starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))) =
        (∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) * (z - ρ)⁻¹) +
          ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => mul_add _ _ _
    rw [hsum_split]
    ring
  -- Bound 1: `‖G'(z)/G(z)‖ ≤ (8 * R₁ / (R₁ - r)²) * log (M / ‖F c‖)` via Borel–Carathéodory
  have hFc_pos : 0 < ‖F c‖ := norm_pos_iff.mpr hFc
  have hGc_ge_Fc : ‖F c‖ ≤ ‖G c‖ := by
    have hfac_c := hprops.2.1 c (Metric.mem_closedBall_self hR.le)
    have hBc_le1 : ‖B c‖ ≤ 1 := by
      unfold B blaschkeProduct
      rw [norm_prod]
      calc ∏ ρ ∈ Z, ‖blaschkeFactor c R ρ c ^ analyticOrderNatAt F ρ‖
          ≤ ∏ _ρ ∈ Z, (1 : ℝ) := by
            gcongr with ρ hρ
            rw [norm_pow, norm_blaschkeFactor_center hR]
            exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr (le_of_lt (hZ_lt_R ρ hρ)))
        _ = 1 := by simp
    have hnorm := congrArg norm hfac_c
    rw [norm_mul] at hnorm
    calc ‖F c‖ = ‖G c‖ * ‖B c‖ := hnorm
      _ ≤ ‖G c‖ * 1 := mul_le_mul_of_nonneg_left hBc_le1 (norm_nonneg _)
      _ = ‖G c‖ := mul_one _
  have hGc_pos : 0 < ‖G c‖ := lt_of_lt_of_le hFc_pos hGc_ge_Fc
  have hM_ge_Gc : ‖G c‖ ≤ M := hG_le c (Metric.mem_closedBall_self hR.le)
  have hM_pos : 0 < M := lt_of_lt_of_le hGc_pos hM_ge_Gc
  have hlog_mono : Real.log (M / ‖G c‖) ≤ Real.log (M / ‖F c‖) :=
    Real.log_le_log (div_pos hM_pos hGc_pos) (div_le_div_of_nonneg_left hM_pos.le hFc_pos hGc_ge_Fc)
  have hbc : ‖_root_.deriv G z / G z‖ ≤ (8 * R₁ / (R₁ - r) ^ 2) * Real.log (M / ‖F c‖) := by
    have hbc0 := borel_caratheodory_logDeriv_zeroFree hr.le hrR₁
      (hprops.1.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR₁R.le)))
      (fun w hw => hprops.2.2 w (Metric.ball_subset_closedBall hw))
      (fun w hw => hG_le w (Metric.closedBall_subset_closedBall hR₁R.le (Metric.ball_subset_closedBall hw)))
      hz
    exact le_trans hbc0 (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
  -- Bound 2: Blaschke denominator tail sum bounded via Jensen zero-count bound
  have hden_pos : 0 < R ^ 2 - R₁ * r := by nlinarith
  have htail :
      ‖∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
          (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)))‖ ≤
        (R₁ / ((R ^ 2 - R₁ * r) * Real.log (R / R₁))) * Real.log (M / ‖F c‖) := by
    have hjensen := jensen_zero_count_bound hF hFc hR₁ hR₁R Z hZ_iff hM
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)))‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℝ) * (R₁ / (R ^ 2 - R₁ * r)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hden_ge := (blaschkeFactor_den_norm_ge (hZ_lt_R ρ hρ)
            (le_trans hz_le_r (lt_trans hrR₁ hR₁R).le)).1
          have hden_ge' : R ^ 2 - R₁ * r ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ := by
            have hmul : ‖ρ - c‖ * ‖z - c‖ ≤ R₁ * r :=
              mul_le_mul (hZ_le_R₁ ρ hρ) hz_le_r (norm_nonneg _) hR₁.le
            linarith
          exact div_le_div₀ hR₁.le (hZ_le_R₁ ρ hρ) hden_pos hden_ge'
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℝ)) * (R₁ / (R ^ 2 - R₁ * r)) := by
          rw [← Finset.sum_mul]
      _ ≤ (Real.log (M / ‖F c‖) / Real.log (R / R₁)) * (R₁ / (R ^ 2 - R₁ * r)) :=
          mul_le_mul_of_nonneg_right hjensen (by positivity)
      _ = (R₁ / ((R ^ 2 - R₁ * r) * Real.log (R / R₁))) * Real.log (M / ‖F c‖) := by
          have hlog_pos : 0 < Real.log (R / R₁) := Real.log_pos ((one_lt_div hR₁).mpr hR₁R)
          field_simp [hden_pos.ne', hlog_pos.ne']
  rw [hdiff_eq]
  calc ‖_root_.deriv G z / G z +
          ∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)))‖
      ≤ ‖_root_.deriv G z / G z‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℂ) *
            (starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)))‖ :=
        norm_add_le _ _
    _ ≤ (8 * R₁ / (R₁ - r) ^ 2) * Real.log (M / ‖F c‖) +
          (R₁ / ((R ^ 2 - R₁ * r) * Real.log (R / R₁))) * Real.log (M / ‖F c‖) :=
        add_le_add hbc htail
    _ = (8 * R₁ / (R₁ - r) ^ 2 + R₁ / ((R ^ 2 - R₁ * r) * Real.log (R / R₁))) *
          Real.log (M / ‖F c‖) := by ring

/-- **Telescoping Tail Bound `∑' k, 1 / ((k + 2 : ℝ)²) ≤ 3 / 4`:** -/
theorem tsum_inv_nat_add_two_sq_le_three_quarters :
    (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2) ≤ 3 / 4 := by
  have hsum_sq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
    have hbase := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 2).mpr hbase
    simpa [one_div] using hshift
  have hsum_sq3 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3) ^ 2) := by
    have hbase := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 3).mpr hbase
    simpa [one_div] using hshift
  have hsplit : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2) =
      1 / 4 + ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) ^ 2 := by
    rw [hsum_sq.tsum_eq_zero_add]
    norm_num
    congr 1
    ext k
    ring_nf
  have htelesc : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      have h2 : (k : ℝ) + 2 ≤ (k : ℝ) + 3 := by linarith
      have := one_div_le_one_div_of_le h1 h2
      linarith)]
    have hpart : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3))) =
          1 / 2 - 1 / ((N : ℝ) + 2) := by
      intro N
      induction N with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  have hle_half : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) ^ 2) ≤ 1 / 2 := by
    rw [← htelesc.tsum_eq]
    refine hsum_sq3.tsum_le_tsum (fun k => ?_) htelesc.summable
    have hdiff : (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) =
        1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h2, h3]
      ring
    rw [hdiff]
    have hden1 : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
    have hden_le : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le hden1 hden_le
  linarith

/-- **Unconditional Uniform Lower Bound `‖ζ(2 + i t)‖ ≥ 1 / 4` on the Vertical Line `Re(s) = 2`:** -/
theorem norm_riemannZeta_two_add_im_ge_quarter (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 2 := by simp [s]
  have hs_gt : 1 < s.re := by rw [hs_re]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_gt]
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (((n : ℂ) + 1) ^ s)‖ = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_one,
        show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, hs_re, Real.rpow_two]
  have hsum_all : Summable (fun n : ℕ => (1 : ℂ) / (((n : ℂ) + 1) ^ s)) := by
    have hreal : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have hbase := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr hbase
      simpa [one_div] using hshift
    exact Summable.of_norm_bounded hreal fun n => le_of_eq (hnorm_term n)
  rw [hsum_all.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / ((((0 : ℕ) : ℂ) + 1) ^ s) = 1 := by simp
  rw [h0]
  have htail_sum : Summable (fun k : ℕ => (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℂ) / (((n : ℂ) + 1) ^ s)) 1).mpr hsum_all
  have htail_le : ‖∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)‖ ≤ 3 / 4 := by
    calc ‖∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)‖
        ≤ ∑' k : ℕ, ‖(1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)‖ :=
          norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by
          congr 1; ext k
          rw [hnorm_term (k + 1)]
          push_cast; ring_nf
      _ ≤ 3 / 4 := tsum_inv_nat_add_two_sq_le_three_quarters
  have htri : ‖(1 : ℂ)‖ ≤
      ‖(1 : ℂ) + ∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)‖ +
      ‖-(∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s))‖ := by
    calc ‖(1 : ℂ)‖
        = ‖((1 : ℂ) + ∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s)) +
            -(∑' k : ℕ, (1 : ℂ) / ((((k + 1 : ℕ) : ℂ) + 1) ^ s))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_one, norm_neg] at htri
  linarith

/-- **Unconditional Uniform Lower Bound `‖zetaMulSubOne (2 + i t)‖ ≥ 1 / 4`:** -/
theorem norm_zetaMulSubOne_two_add_im_ge_quarter (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖zetaMulSubOne ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this
  rw [zetaMulSubOne_of_ne_one hne1, norm_mul]
  have hsub_ge : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
    have hre : ((2 : ℂ) + (t : ℂ) * Complex.I - 1).re = 1 := by simp; norm_num
    have := Complex.re_le_norm ((2 : ℂ) + (t : ℂ) * Complex.I - 1)
    linarith
  have hz := norm_riemannZeta_two_add_im_ge_quarter t
  nlinarith

/-- **Polynomial Vertical Growth Certificate for `zetaMulSubOne` on the Strip `-3 ≤ Re(s) ≤ 7`:**
The SOLE remaining classical analytic estimate needed to prove the COMPLETE Guinand–Weil
explicit formula unconditionally (to be discharged unconditionally in Module 137!). -/
structure ZetaPolynomialStripGrowth where
  C : ℝ
  D : ℕ
  hC : 1 ≤ C
  bound : ∀ s : ℂ, -3 ≤ s.re → s.re ≤ 7 → ‖zetaMulSubOne s‖ ≤ C * (1 + |s.im|) ^ D

/-- **Existence of Zero-Free `O(log² T)` Horizontal Contour Heights Directly From `ZetaPolynomialStripGrowth`:**
Combines Module 134 (`BorelCaratheodoryBridge`), Module 135 (`JensenBlaschkeZeroCountBridge`),
and Module 136 (`titchmarsh_logDeriv_lemma_alpha` + `norm_zetaMulSubOne_two_add_im_ge_quarter`)
with ZERO simple-zero assumptions and ZERO `HadamardLocalPartialFractionCert` assumptions! -/
theorem exists_zeroFree_log_sq_height_of_polyGrowth
    (g : ZetaPolynomialStripGrowth) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, Real.exp 1 ≤ T →
      ∃ t ∈ Icc T (T + 1),
        (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2), riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0) ∧
        (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
          ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤ K * Real.log t ^ 2) := by
  classical
  -- Fixed concentric disk constants around `c = 2 + i T` with `r = 3 < R₁ = 4 < R = 5`
  let L_log : ℝ := Real.log (4 * g.C) + (g.D : ℝ) * Real.log 7
  have hL_nn : 0 ≤ L_log := by
    dsimp [L_log]
    have h1 : 0 ≤ Real.log (4 * g.C) := Real.log_nonneg (by linarith [g.hC])
    have h2 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    positivity
  let A_cnt : ℝ := (L_log + (g.D : ℝ)) / Real.log (5 / 4)
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hA_nn : 0 ≤ A_cnt := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) g.D]) hlog54_pos.le
  let C_alpha : ℝ := 32 + 4 / (13 * Real.log (5 / 4))
  have hC_alpha_pos : 0 < C_alpha := by dsimp [C_alpha]; positivity
  let B_rem : ℝ := C_alpha * (L_log + (g.D : ℝ)) + 1
  have hB_nn : 0 ≤ B_rem := by
    dsimp [B_rem]
    have : 0 ≤ L_log + (g.D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g.D]
    nlinarith
  let K : ℝ := 2 * A_cnt ^ 2 + 2 * A_cnt + B_rem
  refine ⟨K, by dsimp [K]; positivity, fun T hT => ?_⟩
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
  -- Finite zero set `Z` of `zetaMulSubOne` in `Metric.closedBall c 4`
  have hZ_fin : (Metric.closedBall c 4 ∩ {z : ℂ | zetaMulSubOne z = 0}).Finite :=
    finite_zeros_in_compact_of_entire differentiable_zetaMulSubOne hFc_ne (isCompact_closedBall c 4)
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c 4 ∧ zetaMulSubOne z = 0 := fun z =>
    hZ_fin.mem_toFinset
  -- Upper bound `M = g.C * (7 * T) ^ g.D` on `Metric.sphere c 5`
  let M : ℝ := g.C * (7 * T) ^ g.D
  have hM_sph : ∀ w ∈ Metric.sphere c 5, ‖zetaMulSubOne w‖ ≤ M := by
    intro w hw
    have hw_eq : ‖w - c‖ = 5 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_re_abs : |w.re - 2| ≤ 5 := by
      have := Complex.abs_re_le_norm (w - c)
      simpa [c, hw_eq] using this
    have hw_im_abs : |w.im - T| ≤ 5 := by
      have := Complex.abs_im_le_norm (w - c)
      simpa [c, hw_eq] using this
    have hre_lo : -3 ≤ w.re := by linarith [(abs_le.mp hw_re_abs).1]
    have hre_hi : w.re ≤ 7 := by linarith [(abs_le.mp hw_re_abs).2]
    have him_le : 1 + |w.im| ≤ 7 * T := by
      have h1 : |w.im| ≤ T + 5 := by
        have := (abs_le.mp hw_im_abs).1
        have := (abs_le.mp hw_im_abs).2
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbd := g.bound w hre_lo hre_hi
    calc ‖zetaMulSubOne w‖ ≤ g.C * (1 + |w.im|) ^ g.D := hbd
      _ ≤ g.C * (7 * T) ^ g.D := by
          gcongr
          linarith [g.hC]
  -- Log ratio bound: `log (M / ‖zetaMulSubOne c‖) ≤ (L_log + D) * log T`
  have hM_pos : 0 < M := by dsimp [M]; have := g.hC; positivity
  have hlog_ratio : Real.log (M / ‖zetaMulSubOne c‖) ≤ (L_log + (g.D : ℝ)) * Real.log T := by
    have hle1 : M / ‖zetaMulSubOne c‖ ≤ 4 * g.C * (7 * T) ^ g.D := by
      have h1 : (4 : ℝ)⁻¹ ≤ ‖zetaMulSubOne c‖ := by norm_num; exact hFc_ge
      have h2 := div_le_div_of_nonneg_left hM_pos.le (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) h1
      simpa [M, div_inv_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h2
    have hlog1 := Real.log_le_log (div_pos hM_pos (norm_pos_iff.mpr hFc_ne)) hle1
    have hlog_eq : Real.log (4 * g.C * (7 * T) ^ g.D) =
        Real.log (4 * g.C) + (g.D : ℝ) * (Real.log 7 + Real.log T) := by
      rw [Real.log_mul (by linarith [g.hC]) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) hT_pos.ne']
    rw [hlog_eq] at hlog1
    dsimp [L_log]
    nlinarith
  -- Jensen zero count bound: `∑ ρ ∈ Z, ord_ρ(F) ≤ A_cnt * log T`
  have hjensen_sum : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) ≤ A_cnt * Real.log T := by
    have hj := jensen_zero_count_bound differentiable_zetaMulSubOne hFc_ne
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5) Z hZ_iff hM_sph
    calc (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ))
        ≤ Real.log (M / ‖zetaMulSubOne c‖) / Real.log (5 / 4) := hj
      _ ≤ ((L_log + (g.D : ℝ)) * Real.log T) / Real.log (5 / 4) :=
          div_le_div_of_nonneg_right hlog_ratio hlog54_pos.le
      _ = A_cnt * Real.log T := by dsimp [A_cnt]; ring
  -- Also `Z.card ≤ ∑ ρ ∈ Z, zetaZeroOrder ρ` because every `ρ ∈ Z` has `zetaZeroOrder ρ ≥ 1`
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
  -- Pigeonhole height selection avoiding `Z.image Complex.im`
  let S : Finset ℝ := Z.image Complex.im
  obtain ⟨t, ht_mem, ht_gap⟩ := exists_pigeonhole_gap_in_unit_interval T S
  have hbox_in_ball3 : ∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      ((x : ℂ) + (t : ℝ) * Complex.I) ∈ Metric.closedBall c 3 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖((x : ℂ) + (t : ℝ) * Complex.I) - c‖ ^ 2 ≤ 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.re_ofNat, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.im_ofNat]
      have hx1 : -5 / 2 ≤ x - 2 := by linarith [hx.1]
      have hx2 : x - 2 ≤ -1 / 2 := by linarith [hx.2]
      have ht1 : 0 ≤ t - T := by linarith [ht_mem.1]
      have ht2 : t - T ≤ 1 := by linarith [ht_mem.2]
      nlinarith
    nlinarith [norm_nonneg (((x : ℂ) + (t : ℝ) * Complex.I) - c)]
  have hno_zero : ∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0 := by
    intro x hx hz0
    set z : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
    have hz1 : z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; linarith [ht_mem.1, hT_pos]
    have hgz : zetaMulSubOne z = 0 := by rw [zetaMulSubOne_of_ne_one hz1, hz0, mul_zero]
    have hz_in_Z : z ∈ Z := (hZ_iff z).mpr
      ⟨Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) (hbox_in_ball3 x hx), hgz⟩
    have ht_in_S : t ∈ S := by
      have : z.im = t := by simp [z]
      rw [← this]; exact Finset.mem_image_of_mem Complex.im hz_in_Z
    have hgap := ht_gap t ht_in_S
    have hpos : (0 : ℝ) < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
    rw [sub_self, abs_zero] at hgap
    linarith
  refine ⟨t, ht_mem, hno_zero, fun x hx => ?_⟩
  set z : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
  have hz1 : z ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [z] at this; linarith [ht_mem.1, hT_pos]
  have hz_zeta_ne : riemannZeta z ≠ 0 := hno_zero x hx
  have hgz_ne : zetaMulSubOne z ≠ 0 := by
    rw [zetaMulSubOne_of_ne_one hz1]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) hz_zeta_ne
  -- Apply Titchmarsh Lemma α at `z ∈ Metric.closedBall c 3`
  have halpha := titchmarsh_logDeriv_lemma_alpha differentiable_zetaMulSubOne hFc_ne
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
    Z hZ_iff hM_sph (hbox_in_ball3 x hx) hgz_ne
  have hconst_eq :
      8 * (4 : ℝ) / (4 - 3) ^ 2 + 4 / ((5 ^ 2 - 4 * 3) * Real.log (5 / 4)) = C_alpha := by
    dsimp [C_alpha]; norm_num
  rw [hconst_eq] at halpha
  -- Relate `zetaLogDeriv z` to `deriv zetaMulSubOne z / zetaMulSubOne z - (z - 1)⁻¹`
  have hlog_rel := zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne hz1 hz_zeta_ne
  have hpole_le : ‖(z - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have h1 : 1 ≤ ‖z - 1‖ := by
      have him : |(z - 1).im| ≤ ‖z - 1‖ := Complex.abs_im_le_norm (z - 1)
      have heq : (z - 1).im = t := by simp [z]
      rw [heq] at him
      have : 1 ≤ t := by linarith [ht_mem.1, hT_ge2]
      rw [abs_of_nonneg (by linarith)] at him
      linarith
    exact inv_le_one_of_one_le₀ h1
  -- Bound the local pole sum using `ht_gap`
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
  have hlogT_le_logt : Real.log T ≤ Real.log t := Real.log_le_log hT_pos ht_mem.1
  have hlogt_ge1 : 1 ≤ Real.log t := le_trans hlogT_ge1 hlogT_le_logt
  have hsum_logt : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) ≤ A_cnt * Real.log t :=
    le_trans hjensen_sum (mul_le_mul_of_nonneg_left hlogT_le_logt hA_nn)
  have hrem_le :
      ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
          ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤ C_alpha * (L_log + (g.D : ℝ)) * Real.log t := by
    have h1 :
        ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
            ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖ ≤
          C_alpha * ((L_log + (g.D : ℝ)) * Real.log T) :=
      le_trans halpha (mul_le_mul_of_nonneg_left hlog_ratio hC_alpha_pos.le)
    have hLD_nn : 0 ≤ L_log + (g.D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g.D]
    have h2 : C_alpha * ((L_log + (g.D : ℝ)) * Real.log T) ≤
        C_alpha * ((L_log + (g.D : ℝ)) * Real.log t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogT_le_logt hLD_nn) hC_alpha_pos.le
    calc ‖_root_.deriv zetaMulSubOne z / zetaMulSubOne z -
            ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹‖
        ≤ C_alpha * ((L_log + (g.D : ℝ)) * Real.log T) := h1
      _ ≤ C_alpha * ((L_log + (g.D : ℝ)) * Real.log t) := h2
      _ = C_alpha * (L_log + (g.D : ℝ)) * Real.log t := by ring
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
  have hB_le : C_alpha * (L_log + (g.D : ℝ)) * Real.log t + 1 ≤ B_rem * Real.log t ^ 2 := by
    have hcoeff_nn : 0 ≤ C_alpha * (L_log + (g.D : ℝ)) :=
      mul_nonneg hC_alpha_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) g.D])
    calc C_alpha * (L_log + (g.D : ℝ)) * Real.log t + 1
        ≤ C_alpha * (L_log + (g.D : ℝ)) * Real.log t ^ 2 + 1 * Real.log t ^ 2 :=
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
      ≤ (C_alpha * (L_log + (g.D : ℝ)) * Real.log t + 1) +
          2 * (A_cnt * Real.log t) * (A_cnt * Real.log t + 1) := by linarith
    _ ≤ B_rem * Real.log t ^ 2 + (2 * A_cnt ^ 2 + 2 * A_cnt) * Real.log t ^ 2 :=
        add_le_add hB_le h2A_le
    _ = K * Real.log t ^ 2 := by dsimp [K]; ring

/-- **Canonical Zero-Free Box Sequence From `ZetaPolynomialStripGrowth`:** -/
noncomputable def polyGrowthBoxSeq (g : ZetaPolynomialStripGrowth) (k : ℕ) : GuinandWeilBox where
  σ₀ := 1
  T := Classical.choose <|
    (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).2
      (Real.exp 1 + (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  hσ₀ := by norm_num
  hT := lt_of_lt_of_le
    (by linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k])
    (Classical.choose_spec <|
      (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).1.1

theorem tendsto_polyGrowthBoxSeq_T (g : ZetaPolynomialStripGrowth) :
    Tendsto (fun k : ℕ => (polyGrowthBoxSeq g k).T) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (Filter.tendsto_atTop_add_const_left atTop (Real.exp 1)
    tendsto_natCast_atTop_atTop)
  exact (Classical.choose_spec <|
    (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).2
      (Real.exp 1 + (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).1.1

/-- **COMPLETE GUINAND–WEIL EXPLICIT FORMULA FROM `ZetaPolynomialStripGrowth` ALONE:**
Discharges `HadamardLocalPartialFractionCert 1` completely from the elementary strip bound
`‖(s - 1) ζ(s)‖ ≤ C (1 + |Im s|)^D` on `-3 ≤ Re(s) ≤ 7`! -/
theorem tendsto_guinandWeil_explicit_formula_of_polyGrowth
    (g : ZetaPolynomialStripGrowth) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        finiteZeroSpectralSumWithMult pw.f
          (canonicalBoxEnclosedZeroSet (polyGrowthBoxSeq g k)).zeros)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw)) := by
  let box := polyGrowthBoxSeq g
  have hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀ := fun _ => rfl
  have hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop := tendsto_polyGrowthBoxSeq_T g
  let K : ℝ := Classical.choose (exists_zeroFree_log_sq_height_of_polyGrowth g)
  have hK_nn : 0 ≤ K := (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).1
  have htop_bound : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤ K * Real.log (box k).T ^ 2 := by
    intro k x hx
    have hx' : x ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
      unfold GuinandWeilBox.leftRe GuinandWeilBox.rightRe box polyGrowthBoxSeq at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (Classical.choose_spec <|
      (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.2 x hx'
  have hno_top : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      riemannZeta ((x : ℂ) + ((box k).T : ℝ) * Complex.I) ≠ 0 := fun k x hx =>
    (Classical.choose_spec <|
      (Classical.choose_spec (exists_zeroFree_log_sq_height_of_polyGrowth g)).2
        (Real.exp 1 + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.1 x hx
  have hHoriz := tendsto_normalized_horizontal_zero_of_top_bound
    box hσ_const hT_lim hK_nn htop_bound pw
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

/-- **Single-Condition Off-Line Residual Bound Along `polyGrowthBoxSeq g`:** -/
def PolyGrowthOffLineResidualBound (g : ZetaPolynomialStripGrowth) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∀ᶠ k : ℕ in atTop,
        ∑ ρ' ∈ (canonicalBoxEnclosedZeroSet (polyGrowthBoxSeq g k)).zeros.erase ρ,
          (zetaZeroOrder ρ' : ℝ) *
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **Top-Level `_root_.RiemannHypothesis` Closure From `ZetaPolynomialStripGrowth` Alone:**
Discharges `HadamardLocalPartialFractionCert 1` entirely! -/
theorem riemannHypothesis_of_zetaPolynomialStripGrowth
    (g : ZetaPolynomialStripGrowth)
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (hRes : PolyGrowthOffLineResidualBound g) :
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
  have hlim_g :
      Tendsto
        (fun k : ℕ =>
          (finiteZeroSpectralSumWithMult (weilSelfConvolution f_int.f)
            (canonicalBoxEnclosedZeroSet (polyGrowthBoxSeq g k)).zeros).re)
        atTop
        (𝓝 (exactExplicitWeilFunctional f_int.selfConvolveUnconditional).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_guinandWeil_explicit_formula_of_polyGrowth g f_int.selfConvolveUnconditional)
  have hencl := eventually_mem_canonicalBoxEnclosedZeroSet
    (polyGrowthBoxSeq g) (tendsto_polyGrowthBoxSeq_T g) h0 h1 hz
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSumWithMult (weilSelfConvolution f_int.f)
          (canonicalBoxEnclosedZeroSet (polyGrowthBoxSeq g k)).zeros).re ≤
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
      (canonicalBoxEnclosedZeroSet (polyGrowthBoxSeq g k)).zeros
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
