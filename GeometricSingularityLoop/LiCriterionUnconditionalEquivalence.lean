module

public import GeometricSingularityLoop.PringsheimNonnegativeSeriesBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Reduction of Any Nontrivial Zero of `riemannZeta` into `CriticalStripZero`:** -/
theorem mem_criticalStrip_of_nontrivial_zeta_zero
    {s : ℂ} (hs : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (↑n + 1)) (hne1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hre_le : s.re ≤ 0 := not_lt.mp hle
    have hnot_even : ∀ n : ℕ, s ≠ -2 * ((n : ℂ) + 1) := not_exists.mp hnt
    have hs0 : s ≠ 0 := fun h => by
      subst h
      have h0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
      exact h0_ne hs
    have h1s_re : 1 ≤ (1 - s).re := by simp; linarith
    have hz1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re
    have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hc_ne : completedRiemannZeta (1 - s) ≠ 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne0] at hz1s
      exact left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hz1s)
    rw [completedRiemannZeta_one_sub] at hc_ne
    rw [riemannZeta_def_of_ne_zero hs0] at hs
    have hGs0 : Complex.Gammaℝ s = 0 := by
      by_contra hGs
      exact hc_ne ((div_eq_zero_iff.mp hs).resolve_right hGs)
    rw [Complex.Gammaℝ_eq_zero_iff] at hGs0
    rcases hGs0 with ⟨m, hm⟩
    cases m with
    | zero => exact hs0 (by simpa using hm)
    | succ k =>
      apply hnot_even k
      rw [hm]; push_cast; ring
  · by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs

/-- **Conjugate Critical-Strip Zero (`ρ ↦ conj ρ` on `CriticalStripZero`):** -/
noncomputable def criticalStripZeroConj (ρ : CriticalStripZero) : CriticalStripZero :=
  ⟨starRingEnd ℂ ρ.val, by
    have h0 := ρ.property.1
    have h1 := ρ.property.2.1
    have hz := ρ.property.2.2
    have hne1 : ρ.val ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    refine ⟨by simpa using h0, by simpa using h1, ?_⟩
    rw [riemannZeta_conj hne1, hz, map_zero]⟩

/-- **Linear Denominator of Li's Spectral Resolvent (`D(u, z) := (1 - z) * u + z`):** -/
noncomputable def liDenom (u z : ℂ) : ℂ := (1 - z) * u + z

/-- **Exact Factorization `liDenom u z = u * (1 - liOrb u * z)` for `u ≠ 0`:** -/
theorem liDenom_eq_mul_one_sub_liOrb {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    liDenom u z = u * (1 - liOrb u * z) := by
  unfold liDenom liOrb
  field_simp [hu]
  ring

/-- **Combined Quadratic-Denominator Form of `liSpectralTerm ρ z`:**
When `liDenom ρ z ≠ 0` and `liDenom (conj ρ) z ≠ 0`, combining the two conjugate reciprocals
cancels the leading `O(|ρ.im|)` numerator and leaves an `O((1 + |ρ.im|)⁻²)` term. -/
theorem liSpectralTerm_eq_combined (ρ : CriticalStripZero) {z : ℂ}
    (hd1 : liDenom ρ.val z ≠ 0) (hd2 : liDenom (starRingEnd ℂ ρ.val) z ≠ 0) :
    liSpectralTerm ρ z =
      (zetaZeroOrder ρ.val : ℂ) * (z / (1 - z)) *
        (((1 - z) * (ρ.val.re : ℂ) + z) /
          (liDenom ρ.val z * liDenom (starRingEnd ℂ ρ.val) z)) := by
  unfold liSpectralTerm liDenom at *
  have hsum_inv :
      ((1 - z) * ρ.val + z)⁻¹ + ((1 - z) * starRingEnd ℂ ρ.val + z)⁻¹ =
        (((1 - z) * ρ.val + z) + ((1 - z) * starRingEnd ℂ ρ.val + z)) /
          (((1 - z) * ρ.val + z) * ((1 - z) * starRingEnd ℂ ρ.val + z)) :=
    inv_add_inv hd1 hd2
  have hadd_conj : ρ.val + starRingEnd ℂ ρ.val = 2 * (ρ.val.re : ℂ) := by
    simpa using Complex.add_conj ρ.val
  have hnum : ((1 - z) * ρ.val + z) + ((1 - z) * starRingEnd ℂ ρ.val + z) =
      2 * ((1 - z) * (ρ.val.re : ℂ) + z) := by
    calc ((1 - z) * ρ.val + z) + ((1 - z) * starRingEnd ℂ ρ.val + z)
        = (1 - z) * (ρ.val + starRingEnd ℂ ρ.val) + 2 * z := by ring
      _ = (1 - z) * (2 * (ρ.val.re : ℂ)) + 2 * z := by rw [hadd_conj]
      _ = 2 * ((1 - z) * (ρ.val.re : ℂ) + z) := by ring
  rw [hsum_inv, hnum]
  ring

/-- **Uniform Linear Lower Bound on `‖liDenom u z‖` Near Any Positive Real `r ∈ (0, 1)`:**
For `ε = min (r / 8) ((1 - r) / 8)`, `c₀ = min (r / 6) ((1 - r) / 4)`, every `u` in the open
critical strip `0 < u.re < 1`, and every `z ∈ Metric.ball (r : ℂ) ε`,
`c₀ * (1 + |u.im|) ≤ ‖liDenom u z‖`. -/
theorem norm_liDenom_ge_on_real_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u : ℂ} (hu0 : 0 < u.re) (hu1 : u.re < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (r : ℂ) (min (r / 8) ((1 - r) / 8))) :
    min (r / 6) ((1 - r) / 4) * (1 + |u.im|) ≤ ‖liDenom u z‖ := by
  let ε : ℝ := min (r / 8) ((1 - r) / 8)
  have hε_le_r : ε ≤ r / 8 := min_le_left _ _
  have hε_le_1r : ε ≤ (1 - r) / 8 := min_le_right _ _
  have hzr : ‖z - (r : ℂ)‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hdiff : liDenom u z - liDenom u (r : ℂ) = (z - (r : ℂ)) * (1 - u) := by
    unfold liDenom; ring
  have h1u_le : ‖1 - u‖ ≤ 1 + |u.im| := by
    have hdecomp : (1 : ℂ) - u = ((1 - u.re : ℝ) : ℂ) - ((u.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖((1 - u.re : ℝ) : ℂ) - ((u.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((1 - u.re : ℝ) : ℂ)‖ + ‖((u.im : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = (1 - u.re) + |u.im| := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
              norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |u.im| := by linarith
  have hre_r : r ≤ ‖liDenom u (r : ℂ)‖ := by
    have hre_eq : (liDenom u (r : ℂ)).re = (1 - r) * u.re + r := by
      unfold liDenom
      simp [Complex.mul_re]
    have hpos : 0 ≤ (1 - r) * u.re := mul_nonneg (by linarith) hu0.le
    calc r ≤ (1 - r) * u.re + r := by linarith
      _ = (liDenom u (r : ℂ)).re := hre_eq.symm
      _ ≤ ‖liDenom u (r : ℂ)‖ := Complex.re_le_norm _
  have him_r : (1 - r) * |u.im| ≤ ‖liDenom u (r : ℂ)‖ := by
    have him_eq : (liDenom u (r : ℂ)).im = (1 - r) * u.im := by
      unfold liDenom
      simp [Complex.mul_im]
    calc (1 - r) * |u.im| = |(1 - r) * u.im| := by
          rw [abs_mul, abs_of_pos (show 0 < 1 - r by linarith)]
      _ = |(liDenom u (r : ℂ)).im| := by rw [him_eq]
      _ ≤ ‖liDenom u (r : ℂ)‖ := Complex.abs_im_le_norm _
  have htri : ‖liDenom u (r : ℂ)‖ - ‖(z - (r : ℂ)) * (1 - u)‖ ≤ ‖liDenom u z‖ := by
    have h1 : liDenom u (r : ℂ) = liDenom u z - (liDenom u z - liDenom u (r : ℂ)) := by ring
    have h2 := norm_sub_le (liDenom u z) (liDenom u z - liDenom u (r : ℂ))
    rw [← h1, hdiff] at h2
    linarith
  have hpert : ‖(z - (r : ℂ)) * (1 - u)‖ ≤ ε * (1 + |u.im|) := by
    rw [norm_mul]
    exact mul_le_mul hzr.le h1u_le (norm_nonneg _) (by positivity)
  by_cases him2 : |u.im| ≤ 2
  · have hpert_le : ‖(z - (r : ℂ)) * (1 - u)‖ ≤ 3 * (r / 8) := by
      calc ‖(z - (r : ℂ)) * (1 - u)‖ ≤ ε * (1 + |u.im|) := hpert
        _ ≤ (r / 8) * 3 := mul_le_mul hε_le_r (by linarith) (by positivity) (by linarith)
        _ = 3 * (r / 8) := by ring
    have hge : r / 2 ≤ ‖liDenom u z‖ := by linarith
    calc min (r / 6) ((1 - r) / 4) * (1 + |u.im|)
        ≤ (r / 6) * 3 := mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by linarith)
      _ = r / 2 := by ring
      _ ≤ ‖liDenom u z‖ := hge
  · have him_gt : 2 < |u.im| := not_le.mp him2
    have h1_im : 1 + |u.im| ≤ (3 / 2) * |u.im| := by linarith
    have hpert_le : ‖(z - (r : ℂ)) * (1 - u)‖ ≤ (3 / 16) * (1 - r) * |u.im| := by
      calc ‖(z - (r : ℂ)) * (1 - u)‖ ≤ ε * (1 + |u.im|) := hpert
        _ ≤ ((1 - r) / 8) * ((3 / 2) * |u.im|) :=
            mul_le_mul hε_le_1r h1_im (by positivity) (by linarith)
        _ = (3 / 16) * (1 - r) * |u.im| := by ring
    have hge : ((1 - r) / 2) * |u.im| ≤ ‖liDenom u z‖ := by nlinarith
    have hhalf_im : ((1 - r) / 4) * (1 + |u.im|) ≤ ((1 - r) / 2) * |u.im| := by nlinarith
    calc min (r / 6) ((1 - r) / 4) * (1 + |u.im|)
        ≤ ((1 - r) / 4) * (1 + |u.im|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ ((1 - r) / 2) * |u.im| := hhalf_im
      _ ≤ ‖liDenom u z‖ := hge

/-- **Holomorphicity of `liSpectralSeries` on a Disk Around Any Positive Real `r ∈ (0, 1)`:** -/
theorem differentiableOn_liSpectralSeries_real_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ liSpectralSeries
      (Metric.ball (r : ℂ) (min (r / 8) ((1 - r) / 8))) := by
  let ε : ℝ := min (r / 8) ((1 - r) / 8)
  let c₀ : ℝ := min (r / 6) ((1 - r) / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hc₀_pos : 0 < c₀ := lt_min (by linarith) (by linarith)
  have hε_le_1r : ε ≤ (1 - r) / 8 := min_le_right _ _
  have hε_le_r : ε ≤ r / 8 := min_le_left _ _
  have hz_bounds : ∀ z ∈ Metric.ball (r : ℂ) ε,
      ‖z‖ ≤ 2 ∧ (1 - r) / 2 ≤ ‖1 - z‖ := by
    intro z hz
    have hzr : ‖z - (r : ℂ)‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨?_, ?_⟩
    · calc ‖z‖ = ‖(z - (r : ℂ)) + (r : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (r : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
        _ = ‖z - (r : ℂ)‖ + r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ (r / 8) + r := by linarith
        _ ≤ 2 := by linarith
    · have h1r_norm : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
      have htri : ‖(1 : ℂ) - (r : ℂ)‖ ≤ ‖1 - z‖ + ‖z - (r : ℂ)‖ := by
        have heq : (1 : ℂ) - (r : ℂ) = (1 - z) + (z - (r : ℂ)) := by ring
        rw [heq]; exact norm_add_le _ _
      linarith
  let K₀ : ℝ := (16 / (1 - r)) / c₀ ^ 2
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  unfold liSpectralSeries
  refine differentiableOn_tsum_of_summable_norm
    (summable_criticalStripZero_inv_one_add_sq.mul_left K₀) ?_ Metric.isOpen_ball ?_
  · intro ρ z hz
    have h1z_ne : 1 - z ≠ 0 := by
      intro h0; have hle := (hz_bounds z hz).2; rw [h0, norm_zero] at hle; linarith
    have hd1_ge := norm_liDenom_ge_on_real_ball hr0 hr1 ρ.property.1 ρ.property.2.1 hz
    have hd2_ge := norm_liDenom_ge_on_real_ball hr0 hr1
      (by simpa using ρ.property.1 : 0 < (starRingEnd ℂ ρ.val).re)
      (by simpa using ρ.property.2.1 : (starRingEnd ℂ ρ.val).re < 1) hz
    have hd1_ne : liDenom ρ.val z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd1_ge
      have hpos : 0 < c₀ * (1 + |ρ.val.im|) := by positivity
      linarith
    have hd2_ne : liDenom (starRingEnd ℂ ρ.val) z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd2_ge
      have hpos : 0 < c₀ * (1 + |(starRingEnd ℂ ρ.val).im|) := by positivity
      linarith
    unfold liSpectralTerm
    have hlin : ∀ u : ℂ, DifferentiableAt ℂ (fun w : ℂ => (1 - w) * u + w) z := fun u =>
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).mul_const u).add differentiableAt_id
    have hrat : DifferentiableAt ℂ (fun w : ℂ => w / (1 - w)) z :=
      differentiableAt_id.div ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1z_ne
    have hinv1 : DifferentiableAt ℂ (fun w : ℂ => ((1 - w) * ρ.val + w)⁻¹) z :=
      (hlin ρ.val).inv hd1_ne
    have hinv2 : DifferentiableAt ℂ (fun w : ℂ => ((1 - w) * starRingEnd ℂ ρ.val + w)⁻¹) z :=
      (hlin (starRingEnd ℂ ρ.val)).inv hd2_ne
    exact ((((differentiableAt_const _).mul hrat).mul (hinv1.add hinv2)).div_const 2).differentiableWithinAt
  · intro ρ z hz
    rcases hz_bounds z hz with ⟨hz_le2, h1z_ge⟩
    have hzr : ‖z - (r : ℂ)‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hd1_ge : c₀ * (1 + |ρ.val.im|) ≤ ‖liDenom ρ.val z‖ :=
      norm_liDenom_ge_on_real_ball hr0 hr1 ρ.property.1 ρ.property.2.1 hz
    have hd2_ge : c₀ * (1 + |ρ.val.im|) ≤ ‖liDenom (starRingEnd ℂ ρ.val) z‖ := by
      simpa using norm_liDenom_ge_on_real_ball hr0 hr1
        (by simpa using ρ.property.1 : 0 < (starRingEnd ℂ ρ.val).re)
        (by simpa using ρ.property.2.1 : (starRingEnd ℂ ρ.val).re < 1) hz
    have hd1_ne : liDenom ρ.val z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd1_ge
      linarith [show 0 < c₀ * (1 + |ρ.val.im|) by positivity]
    have hd2_ne : liDenom (starRingEnd ℂ ρ.val) z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd2_ge
      linarith [show 0 < c₀ * (1 + |ρ.val.im|) by positivity]
    rw [liSpectralTerm_eq_combined ρ hd1_ne hd2_ne, norm_mul, norm_mul, Complex.norm_natCast,
        norm_div, norm_div, norm_mul (liDenom ρ.val z) (liDenom (starRingEnd ℂ ρ.val) z)]
    have h1z_le1 : ‖1 - z‖ ≤ 1 := by
      have heq : (1 : ℂ) - z = ((1 - r : ℝ) : ℂ) - (z - (r : ℂ)) := by push_cast; ring
      rw [heq]
      calc ‖((1 - r : ℝ) : ℂ) - (z - (r : ℂ))‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖z - (r : ℂ)‖ := norm_sub_le _ _
        _ = (1 - r) + ‖z - (r : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ (1 - r) + r / 8 := by linarith
        _ ≤ 1 := by linarith
    have hnum_le4 : ‖(1 - z) * (ρ.val.re : ℂ) + z‖ ≤ 4 := by
      calc ‖(1 - z) * (ρ.val.re : ℂ) + z‖
          ≤ ‖(1 - z) * (ρ.val.re : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = ‖1 - z‖ * ρ.val.re + ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ.property.1.le]
        _ ≤ 1 * 1 + 2 := by nlinarith [ρ.property.2.1, norm_nonneg (1 - z)]
        _ ≤ 4 := by norm_num
    have h1r_ne : 1 - r ≠ 0 := by linarith
    have hrat_le : ‖z‖ / ‖1 - z‖ ≤ 4 / (1 - r) := by
      calc ‖z‖ / ‖1 - z‖ ≤ 2 / ((1 - r) / 2) :=
            div_le_div₀ (by norm_num) hz_le2 (by linarith) h1z_ge
        _ = 4 / (1 - r) := by field_simp [h1r_ne]; ring
    have hden_ge : (c₀ * (1 + |ρ.val.im|)) ^ 2 ≤
        ‖liDenom ρ.val z‖ * ‖liDenom (starRingEnd ℂ ρ.val) z‖ := by
      rw [sq]
      exact mul_le_mul hd1_ge hd2_ge (by positivity) (norm_nonneg _)
    have hfrac_le :
        ‖(1 - z) * (ρ.val.re : ℂ) + z‖ /
          (‖liDenom ρ.val z‖ * ‖liDenom (starRingEnd ℂ ρ.val) z‖) ≤
        4 / (c₀ ^ 2 * (1 + |ρ.val.im|) ^ 2) := by
      calc ‖(1 - z) * (ρ.val.re : ℂ) + z‖ /
              (‖liDenom ρ.val z‖ * ‖liDenom (starRingEnd ℂ ρ.val) z‖)
          ≤ 4 / (c₀ * (1 + |ρ.val.im|)) ^ 2 :=
            div_le_div₀ (by norm_num) hnum_le4 (by positivity) hden_ge
        _ = 4 / (c₀ ^ 2 * (1 + |ρ.val.im|) ^ 2) := by rw [mul_pow]
    have h1 := mul_le_mul hrat_le hfrac_le (by positivity) (by positivity)
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have h1im_ne : 1 + |ρ.val.im| ≠ 0 := by positivity
    calc (zetaZeroOrder ρ.val : ℝ) * (‖z‖ / ‖1 - z‖) *
          (‖(1 - z) * (ρ.val.re : ℂ) + z‖ /
            (‖liDenom ρ.val z‖ * ‖liDenom (starRingEnd ℂ ρ.val) z‖))
        = (zetaZeroOrder ρ.val : ℝ) *
            ((‖z‖ / ‖1 - z‖) *
              (‖(1 - z) * (ρ.val.re : ℂ) + z‖ /
                (‖liDenom ρ.val z‖ * ‖liDenom (starRingEnd ℂ ρ.val) z‖))) := by ring
      _ ≤ (zetaZeroOrder ρ.val : ℝ) *
            ((4 / (1 - r)) * (4 / (c₀ ^ 2 * (1 + |ρ.val.im|) ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = K₀ * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by
          dsimp only [K₀]
          field_simp [h1r_ne, hc₀_ne, h1im_ne]
          ring

/-- **Uniform Tail Bound on `liSpectralSeries` Away from `{ρ_max, conj ρ_max}` Along `z_t = (1 - t) * z_max`:** -/
theorem exists_liSpectralTail_bound_along_ray
    (ρ_max : CriticalStripZero) (hR_gt1 : 1 < ‖liOrb ρ_max.val‖) :
    let z_max : ℂ := (liOrb ρ_max.val)⁻¹
    let P : Finset CriticalStripZero := {ρ_max, criticalStripZeroConj ρ_max}
    ∃ (t₀ M_tail : ℝ), 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ M_tail ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        Summable (fun ρ : CriticalStripZero => liSpectralTerm ρ (((1 - t : ℝ) : ℂ) * z_max)) ∧
        ‖∑' ρ : CriticalStripZero,
          if ρ ∈ P then (0 : ℂ) else liSpectralTerm ρ (((1 - t : ℝ) : ℂ) * z_max)‖ ≤ M_tail := by
  classical
  dsimp only
  let R : ℝ := ‖liOrb ρ_max.val‖
  let r : ℝ := 1 / R
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hr0 : 0 < r := div_pos zero_lt_one hR_pos
  have hr1 : r < 1 := (div_lt_one hR_pos).mpr hR_gt1
  let z_max : ℂ := (liOrb ρ_max.val)⁻¹
  have hz_max_norm : ‖z_max‖ = r := by dsimp [z_max, r, R]; rw [norm_inv, one_div]
  let P : Finset CriticalStripZero := {ρ_max, criticalStripZeroConj ρ_max}
  let M_im : ℝ := 4 / (1 - r)
  have hM_im_pos : 0 < M_im := div_pos (by norm_num) (by linarith)
  have hlarge_denom : ∀ {u z : ℂ}, 0 < u.re → u.re < 1 → M_im ≤ |u.im| → ‖z‖ ≤ r →
      ((1 - r) / 4) * (1 + |u.im|) ≤ ‖liDenom u z‖ := by
    intro u z _ _ hu_im hz_le
    have h1z_ge : 1 - r ≤ ‖1 - z‖ := by
      have htri : (1 : ℝ) ≤ ‖1 - z‖ + ‖z‖ := by
        have := norm_add_le (1 - z) z
        simpa using this
      linarith
    have hu_ge : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have hprod_ge : (1 - r) * |u.im| ≤ ‖(1 - z) * u‖ := by
      rw [norm_mul]
      exact mul_le_mul h1z_ge hu_ge (abs_nonneg _) (norm_nonneg _)
    have htri2 : ‖(1 - z) * u‖ - ‖z‖ ≤ ‖liDenom u z‖ := by
      unfold liDenom
      have := norm_sub_le ((1 - z) * u + z) z
      simpa using this
    have h4 : 4 ≤ (1 - r) * |u.im| := by
      have hmul := mul_le_mul_of_nonneg_left hu_im (show (0 : ℝ) ≤ 1 - r by linarith)
      have hcancel : (1 - r) * M_im = 4 := by dsimp [M_im]; field_simp [show 1 - r ≠ 0 by linarith]
      linarith
    nlinarith
  let N_cut : ℕ := Nat.floor M_im + 2
  let B_all : Finset ℂ := (Finset.range N_cut).biUnion unitBandZeros
  let B_fin : Finset ℂ := B_all.filter (fun u => u ≠ ρ_max.val ∧ starRingEnd ℂ u ≠ ρ_max.val)
  have hB_cover : ∀ ρ : CriticalStripZero, ρ ∉ P → |ρ.val.im| < M_im → ρ.val ∈ B_fin := by
    intro ρ hnotP him_lt
    have hne1 : ρ.val ≠ ρ_max.val := fun h => hnotP (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have hne2 : starRingEnd ℂ ρ.val ≠ ρ_max.val := fun h => by
      apply hnotP
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext ?_)))
      dsimp only [criticalStripZeroConj]
      rw [← h, Complex.conj_conj]
    have hlt_N : Nat.floor |ρ.val.im| < N_cut := by
      have h1 : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      have h2 : M_im < (N_cut : ℝ) := by
        have := Nat.lt_floor_add_one M_im
        dsimp [N_cut]; push_cast; linarith
      exact_mod_cast lt_of_le_of_lt h1 (lt_trans him_lt h2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩, hne1, hne2⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  have hB_denom_ne : ∀ u ∈ B_fin,
      liDenom u z_max ≠ 0 ∧ liDenom (starRingEnd ℂ u) z_max ≠ 0 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_all, hne1, hne2⟩
    rcases Finset.mem_biUnion.mp hu_all with ⟨k, _, huk⟩
    rcases (mem_unitBandZeros_iff k u).mp huk with ⟨hu0, _, _, _, _⟩
    have hu_ne0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hu0; linarith
    have hcu_ne0 : starRingEnd ℂ u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu_ne0
    have hli_max_ne : liOrb ρ_max.val ≠ 0 := fun h => by
      have : R = 0 := by dsimp [R]; rw [h, norm_zero]
      linarith
    refine ⟨?_, ?_⟩
    · rw [liDenom_eq_mul_one_sub_liOrb hu_ne0 z_max]
      refine mul_ne_zero hu_ne0 (sub_ne_zero.mpr fun h1 => hne1 ?_)
      have hli_eq : liOrb u = liOrb ρ_max.val := by
        have hm := congrArg (· * liOrb ρ_max.val) h1.symm
        dsimp only [z_max] at hm
        rw [one_mul, mul_assoc, inv_mul_cancel₀ hli_max_ne, mul_one] at hm
        exact hm
      unfold liOrb at hli_eq
      have hinv_eq : u⁻¹ = ρ_max.val⁻¹ := by linear_combination -hli_eq
      exact inv_injective hinv_eq
    · rw [liDenom_eq_mul_one_sub_liOrb hcu_ne0 z_max]
      refine mul_ne_zero hcu_ne0 (sub_ne_zero.mpr fun h1 => hne2 ?_)
      have hli_eq : liOrb (starRingEnd ℂ u) = liOrb ρ_max.val := by
        have hm := congrArg (· * liOrb ρ_max.val) h1.symm
        dsimp only [z_max] at hm
        rw [one_mul, mul_assoc, inv_mul_cancel₀ hli_max_ne, mul_one] at hm
        exact hm
      unfold liOrb at hli_eq
      have hinv_eq : (starRingEnd ℂ u)⁻¹ = ρ_max.val⁻¹ := by linear_combination -hli_eq
      exact inv_injective hinv_eq
  let d_fin : ℝ :=
    if h : B_fin.Nonempty then
      min 1 (B_fin.inf' h (fun u => min ‖liDenom u z_max‖ ‖liDenom (starRingEnd ℂ u) z_max‖))
    else 1
  have hd_fin_pos : 0 < d_fin := by
    dsimp only [d_fin]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro u hu
      exact lt_min (norm_pos_iff.mpr (hB_denom_ne u hu).1)
        (norm_pos_iff.mpr (hB_denom_ne u hu).2)
    · exact zero_lt_one
  let t₀ : ℝ := min (1 / 2) ((d_fin / 2) / (2 + M_im))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos (half_pos hd_fin_pos) (by positivity))
  have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀_pert : t₀ * (2 + M_im) ≤ d_fin / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) ((d_fin / 2) / (2 + M_im)))
      (show 0 ≤ 2 + M_im by positivity)
    have hcancel : ((d_fin / 2) / (2 + M_im)) * (2 + M_im) = d_fin / 2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  let c_unif : ℝ := min ((1 - r) / 4) ((d_fin / 2) / (1 + M_im))
  have hc_unif_pos : 0 < c_unif := lt_min (by linarith) (div_pos (half_pos hd_fin_pos) (by positivity))
  let K_ray : ℝ := (4 / (1 - r)) / c_unif ^ 2
  have hK_ray_pos : 0 < K_ray := by dsimp [K_ray]; positivity
  let M_tail : ℝ := K_ray * ∑' ρ : CriticalStripZero, (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2
  have hM_tail_nn : 0 ≤ M_tail := mul_nonneg hK_ray_pos.le
    (tsum_nonneg fun _ => by positivity)
  refine ⟨t₀, M_tail, ht₀_pos, ht₀_le_half, hM_tail_nn, fun t ht_pos ht_le => ?_⟩
  let z_t : ℂ := ((1 - t : ℝ) : ℂ) * z_max
  have h1t_pos : 0 < 1 - t := by linarith
  have hzt_norm : ‖z_t‖ = (1 - t) * r := by
    dsimp only [z_t]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t_pos.le, hz_max_norm]
  have hzt_lt_r : ‖z_t‖ < r := by rw [hzt_norm]; nlinarith
  have hterm_bound : ∀ ρ : CriticalStripZero, ρ ∉ P →
      ‖liSpectralTerm ρ z_t‖ ≤
        K_ray * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by
    intro ρ hnotP
    have hdenom_pair :
        c_unif * (1 + |ρ.val.im|) ≤ ‖liDenom ρ.val z_t‖ ∧
        c_unif * (1 + |ρ.val.im|) ≤ ‖liDenom (starRingEnd ℂ ρ.val) z_t‖ := by
      by_cases him_lt : |ρ.val.im| < M_im
      · have hmemB : ρ.val ∈ B_fin := hB_cover ρ hnotP him_lt
        have hneB : B_fin.Nonempty := ⟨ρ.val, hmemB⟩
        have hdf_le : d_fin ≤ min ‖liDenom ρ.val z_max‖ ‖liDenom (starRingEnd ℂ ρ.val) z_max‖ := by
          dsimp only [d_fin]
          rw [dite_eq_left hneB]
          exact le_trans (min_le_right _ _) (Finset.inf'_le _ hmemB)
        have h1u_bound : ∀ u : ℂ, 0 < u.re → u.re < 1 → |u.im| < M_im →
            ‖liDenom u z_t - liDenom u z_max‖ ≤ d_fin / 2 := by
          intro u hu0 hu1 huim
          have hdiff : liDenom u z_t - liDenom u z_max = -((t : ℂ) * z_max * (1 - u)) := by
            dsimp only [z_t]; unfold liDenom; push_cast; ring
          have h1u : ‖1 - u‖ ≤ 2 + M_im := by
            have hdecomp : (1 : ℂ) - u = ((1 - u.re : ℝ) : ℂ) - ((u.im : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [hdecomp]
            calc ‖((1 - u.re : ℝ) : ℂ) - ((u.im : ℝ) : ℂ) * Complex.I‖
                ≤ ‖((1 - u.re : ℝ) : ℂ)‖ + ‖((u.im : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
              _ = (1 - u.re) + |u.im| := by
                  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
                      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 2 + M_im := by linarith
          rw [hdiff, norm_neg, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ht_pos.le, hz_max_norm]
          calc t * r * ‖1 - u‖ ≤ t * 1 * (2 + M_im) := by
                have h1 : t * r ≤ t * 1 := mul_le_mul_of_nonneg_left hr1.le ht_pos.le
                exact mul_le_mul h1 h1u (norm_nonneg _) (by positivity)
            _ = t * (2 + M_im) := by ring
            _ ≤ t₀ * (2 + M_im) := mul_le_mul_of_nonneg_right ht_le (by positivity)
            _ ≤ d_fin / 2 := ht₀_pert
        have hd1_ge : d_fin / 2 ≤ ‖liDenom ρ.val z_t‖ := by
          have h0 : d_fin ≤ ‖liDenom ρ.val z_max‖ := le_trans hdf_le (min_le_left _ _)
          have h1 := h1u_bound ρ.val ρ.property.1 ρ.property.2.1 him_lt
          have h2 : ‖liDenom ρ.val z_max‖ ≤
              ‖liDenom ρ.val z_t‖ + ‖liDenom ρ.val z_t - liDenom ρ.val z_max‖ := by
            have := norm_sub_le (liDenom ρ.val z_t) (liDenom ρ.val z_t - liDenom ρ.val z_max)
            simpa using this
          linarith
        have hd2_ge : d_fin / 2 ≤ ‖liDenom (starRingEnd ℂ ρ.val) z_t‖ := by
          have h0 : d_fin ≤ ‖liDenom (starRingEnd ℂ ρ.val) z_max‖ := le_trans hdf_le (min_le_right _ _)
          have h1 := h1u_bound (starRingEnd ℂ ρ.val) (by simpa using ρ.property.1)
            (by simpa using ρ.property.2.1) (by simpa using him_lt)
          have h2 : ‖liDenom (starRingEnd ℂ ρ.val) z_max‖ ≤
              ‖liDenom (starRingEnd ℂ ρ.val) z_t‖ +
                ‖liDenom (starRingEnd ℂ ρ.val) z_t - liDenom (starRingEnd ℂ ρ.val) z_max‖ := by
            have := norm_sub_le (liDenom (starRingEnd ℂ ρ.val) z_t)
              (liDenom (starRingEnd ℂ ρ.val) z_t - liDenom (starRingEnd ℂ ρ.val) z_max)
            simpa using this
          linarith
        have hcu_le : c_unif * (1 + |ρ.val.im|) ≤ d_fin / 2 := by
          calc c_unif * (1 + |ρ.val.im|)
              ≤ ((d_fin / 2) / (1 + M_im)) * (1 + M_im) :=
                mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
            _ = d_fin / 2 := div_mul_cancel₀ _ (by positivity)
        exact ⟨le_trans hcu_le hd1_ge, le_trans hcu_le hd2_ge⟩
      · have him_ge : M_im ≤ |ρ.val.im| := not_lt.mp him_lt
        have hd1 := hlarge_denom ρ.property.1 ρ.property.2.1 him_ge hzt_lt_r.le
        have hd2 := hlarge_denom (by simpa using ρ.property.1 : 0 < (starRingEnd ℂ ρ.val).re)
          (by simpa using ρ.property.2.1 : (starRingEnd ℂ ρ.val).re < 1)
          (by simpa using him_ge) hzt_lt_r.le
        have hcu_le : c_unif * (1 + |ρ.val.im|) ≤ ((1 - r) / 4) * (1 + |ρ.val.im|) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        exact ⟨le_trans hcu_le hd1, le_trans hcu_le (by simpa using hd2)⟩
    have hd1_ne : liDenom ρ.val z_t ≠ 0 := by
      intro h0; have h := hdenom_pair.1; rw [h0, norm_zero] at h
      linarith [show 0 < c_unif * (1 + |ρ.val.im|) by positivity]
    have hd2_ne : liDenom (starRingEnd ℂ ρ.val) z_t ≠ 0 := by
      intro h0; have h := hdenom_pair.2; rw [h0, norm_zero] at h
      linarith [show 0 < c_unif * (1 + |ρ.val.im|) by positivity]
    rw [liSpectralTerm_eq_combined ρ hd1_ne hd2_ne, norm_mul, norm_mul, Complex.norm_natCast,
        norm_div, norm_div, norm_mul (liDenom ρ.val z_t) (liDenom (starRingEnd ℂ ρ.val) z_t)]
    have hzt_le1 : ‖z_t‖ ≤ 1 := le_trans hzt_lt_r.le hr1.le
    have h1zt_ge : 1 - r ≤ ‖1 - z_t‖ := by
      have htri : (1 : ℝ) ≤ ‖1 - z_t‖ + ‖z_t‖ := by
        have := norm_add_le (1 - z_t) z_t
        simpa using this
      linarith
    have h1zt_le2 : ‖1 - z_t‖ ≤ 2 := by
      calc ‖1 - z_t‖ ≤ ‖(1 : ℂ)‖ + ‖z_t‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hnum_le : ‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖ ≤ 4 := by
      calc ‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖
          ≤ ‖(1 - z_t) * (ρ.val.re : ℂ)‖ + ‖z_t‖ := norm_add_le _ _
        _ = ‖1 - z_t‖ * ρ.val.re + ‖z_t‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ.property.1.le]
        _ ≤ 2 * 1 + 1 := by nlinarith [ρ.property.2.1, norm_nonneg (1 - z_t)]
        _ ≤ 4 := by norm_num
    have hrat_le : ‖z_t‖ / ‖1 - z_t‖ ≤ 1 / (1 - r) :=
      div_le_div₀ zero_le_one hzt_le1 (by linarith) h1zt_ge
    have hden_ge : (c_unif * (1 + |ρ.val.im|)) ^ 2 ≤
        ‖liDenom ρ.val z_t‖ * ‖liDenom (starRingEnd ℂ ρ.val) z_t‖ := by
      rw [sq]
      exact mul_le_mul hdenom_pair.1 hdenom_pair.2 (by positivity) (norm_nonneg _)
    have hfrac_le :
        ‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖ /
          (‖liDenom ρ.val z_t‖ * ‖liDenom (starRingEnd ℂ ρ.val) z_t‖) ≤
        4 / (c_unif ^ 2 * (1 + |ρ.val.im|) ^ 2) := by
      calc ‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖ /
              (‖liDenom ρ.val z_t‖ * ‖liDenom (starRingEnd ℂ ρ.val) z_t‖)
          ≤ 4 / (c_unif * (1 + |ρ.val.im|)) ^ 2 :=
            div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
        _ = 4 / (c_unif ^ 2 * (1 + |ρ.val.im|) ^ 2) := by rw [mul_pow]
    have hprod := mul_le_mul hrat_le hfrac_le (by positivity) (by positivity)
    have h1r_ne : 1 - r ≠ 0 := by linarith
    have hc_unif_ne : c_unif ≠ 0 := hc_unif_pos.ne'
    have h1im_ne : 1 + |ρ.val.im| ≠ 0 := by positivity
    calc (zetaZeroOrder ρ.val : ℝ) * (‖z_t‖ / ‖1 - z_t‖) *
          (‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖ /
            (‖liDenom ρ.val z_t‖ * ‖liDenom (starRingEnd ℂ ρ.val) z_t‖))
        = (zetaZeroOrder ρ.val : ℝ) *
            ((‖z_t‖ / ‖1 - z_t‖) *
              (‖(1 - z_t) * (ρ.val.re : ℂ) + z_t‖ /
                (‖liDenom ρ.val z_t‖ * ‖liDenom (starRingEnd ℂ ρ.val) z_t‖))) := by ring
      _ ≤ (zetaZeroOrder ρ.val : ℝ) *
            ((1 / (1 - r)) * (4 / (c_unif ^ 2 * (1 + |ρ.val.im|) ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = K_ray * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by
          dsimp only [K_ray]
          field_simp [h1r_ne, hc_unif_ne, h1im_ne]
  let tail_fn : CriticalStripZero → ℂ := fun ρ =>
    if ρ ∈ P then 0 else liSpectralTerm ρ z_t
  have htail_norm_le : ∀ ρ : CriticalStripZero,
      ‖tail_fn ρ‖ ≤ K_ray * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by
    intro ρ
    dsimp only [tail_fn]
    by_cases hP : ρ ∈ P
    · simp only [hP, ↓reduceIte, norm_zero]; positivity
    · simp only [hP, ↓reduceIte]; exact hterm_bound ρ hP
  have htail_norm_sum : Summable (fun ρ : CriticalStripZero => ‖tail_fn ρ‖) :=
    (summable_criticalStripZero_inv_one_add_sq.mul_left K_ray).of_nonneg_of_le
      (fun _ => norm_nonneg _) htail_norm_le
  have htail_sum : Summable tail_fn := htail_norm_sum.of_norm
  have hP_sum : Summable (fun ρ : CriticalStripZero =>
      if ρ ∈ P then liSpectralTerm ρ z_t else 0) :=
    summable_of_ne_finset_zero (s := P) fun ρ hρ => by simp only [hρ, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · refine (hP_sum.add htail_sum).congr fun ρ => ?_
    dsimp only [tail_fn, z_t, z_max]
    by_cases hP : ρ ∈ P <;> simp only [hP, ↓reduceIte, add_zero, zero_add]
  · calc ‖∑' ρ : CriticalStripZero, tail_fn ρ‖
        ≤ ∑' ρ : CriticalStripZero, ‖tail_fn ρ‖ := norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' ρ : CriticalStripZero,
            K_ray * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) :=
          htail_norm_sum.tsum_le_tsum htail_norm_le
            (summable_criticalStripZero_inv_one_add_sq.mul_left K_ray)
      _ = M_tail := by rw [tsum_mul_left]

/-- **FULL 100% UNCONDITIONAL CONVERSE OF LI'S (1997) / BOMBIERI–LAGARIAS (1999) CRITERION:**
`(∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n) → _root_.RiemannHypothesis`
(36th exported `_root_.RiemannHypothesis` closure theorem — requires ONLY non-negativity of
`exactLiCoeff n` for `n ≥ 1`, with ZERO extra hypotheses!). -/
theorem riemannHypothesis_of_exactLiCoeff_nonneg
    (hLi : ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n) : _root_.RiemannHypothesis := by
  classical
  intro s hs hnt hne1
  obtain ⟨h0, h1⟩ := mem_criticalStrip_of_nontrivial_zeta_zero hs hnt hne1
  by_contra hne_half
  have hex_lt : ∃ ρ₀ : CriticalStripZero, ρ₀.val.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · exact ⟨⟨s, h0, h1, hs⟩, hlt⟩
    · refine ⟨criticalStripZeroReflect ⟨s, h0, h1, hs⟩, ?_⟩
      dsimp only [criticalStripZeroReflect, Equiv.coe_fn_mk]
      simp; linarith
  obtain ⟨ρ₀, hρ₀_lt⟩ := hex_lt
  obtain ⟨ρ_max, hR_gt1, hR_bound⟩ := exists_max_norm_liOrb ρ₀ hρ₀_lt
  let R : ℝ := ‖liOrb ρ_max.val‖
  let r : ℝ := 1 / R
  have hR1 : 1 ≤ R := hR_gt1.le
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hr0 : 0 < r := div_pos zero_lt_one hR_pos
  have hr1 : r < 1 := (div_lt_one hR_pos).mpr hR_gt1
  let a : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | m + 1 => exactLiCoeff (m + 1)
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ m => exact hLi (m + 1) (Nat.succ_pos m)
  have ha_tsum_eq : ∀ z : ℂ, (∑' n : ℕ, (a n : ℂ) * z ^ n) = liGeneratingSeries z := fun z => by
    by_cases hsum : Summable (fun n : ℕ => (a n : ℂ) * z ^ n)
    · rw [hsum.tsum_eq_zero_add]
      dsimp only [a, liGeneratingSeries]
      simp
    · have hnot_shift : ¬ Summable (fun m : ℕ => (exactLiCoeff (m + 1) : ℂ) * z ^ (m + 1)) := by
        intro hs_shift
        apply hsum
        exact (summable_nat_add_iff 1).mp hs_shift
      rw [tsum_eq_zero_of_not_summable hsum]
      unfold liGeneratingSeries
      rw [tsum_eq_zero_of_not_summable hnot_shift]
  have ha_sum_lt : ∀ x : ℝ, 0 ≤ x → x < r → Summable (fun n : ℕ => a n * x ^ n) := by
    intro x hx0 hxr
    have hxz : ‖(x : ℂ)‖ < 1 / R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hxr
    have hs_c := (liGeneratingSeries_eq_liSpectralSeries hR1 hR_bound hxz).1
    have hs_r : Summable (fun m : ℕ => exactLiCoeff (m + 1) * x ^ (m + 1)) := by
      have hre := Complex.reCLM.summable hs_c
      refine hre.congr fun m => ?_
      have hc : (exactLiCoeff (m + 1) : ℂ) * (x : ℂ) ^ (m + 1) =
          ((exactLiCoeff (m + 1) * x ^ (m + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc]; exact Complex.ofReal_re _
    exact (summable_nat_add_iff (f := fun n : ℕ => a n * x ^ n) 1).mp hs_r
  let ε_ball : ℝ := min (r / 8) ((1 - r) / 8)
  have hε_ball_pos : 0 < ε_ball := lt_min (by linarith) (by linarith)
  have hg_diff : DifferentiableOn ℂ liSpectralSeries (Metric.ball (r : ℂ) ε_ball) :=
    differentiableOn_liSpectralSeries_real_ball hr0 hr1
  have hg_eq : ∀ z : ℂ, ‖z‖ < r → ‖z - (r : ℂ)‖ < ε_ball →
      liSpectralSeries z = ∑' n : ℕ, (a n : ℂ) * z ^ n := by
    intro z hzr _
    rw [ha_tsum_eq z]
    exact (liGeneratingSeries_eq_liSpectralSeries hR1 hR_bound hzr).2.symm
  have ha_sum_r : Summable (fun n : ℕ => a n * r ^ n) :=
    summable_at_radius_of_analytic_extension ha_nn hr0 ha_sum_lt hε_ball_pos hg_diff hg_eq
  have hli_sum_r : Summable (fun m : ℕ => exactLiCoeff (m + 1) * r ^ (m + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => a n * r ^ n) 1).mpr ha_sum_r
  let C_G : ℝ := ∑' m : ℕ, exactLiCoeff (m + 1) * r ^ (m + 1)
  have hG_bound : ∀ z : ℂ, ‖z‖ < r → ‖liGeneratingSeries z‖ ≤ C_G := by
    intro z hzr
    have hnorm_le : ∀ m : ℕ, ‖(exactLiCoeff (m + 1) : ℂ) * z ^ (m + 1)‖ ≤
        exactLiCoeff (m + 1) * r ^ (m + 1) := fun m => by
      have hm_nn : 0 ≤ exactLiCoeff (m + 1) := hLi (m + 1) (Nat.succ_pos m)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm_nn, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr.le _) hm_nn
    have hsum_norm : Summable (fun m : ℕ => ‖(exactLiCoeff (m + 1) : ℂ) * z ^ (m + 1)‖) :=
      hli_sum_r.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
    unfold liGeneratingSeries
    calc ‖∑' m : ℕ, (exactLiCoeff (m + 1) : ℂ) * z ^ (m + 1)‖
        ≤ ∑' m : ℕ, ‖(exactLiCoeff (m + 1) : ℂ) * z ^ (m + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ C_G := hsum_norm.tsum_le_tsum hnorm_le hli_sum_r
  let z_max : ℂ := (liOrb ρ_max.val)⁻¹
  have hli_max_ne : liOrb ρ_max.val ≠ 0 := fun h => by
    have : R = 0 := by dsimp [R]; rw [h, norm_zero]
    linarith
  have hz_max_ne : z_max ≠ 0 := inv_ne_zero hli_max_ne
  have hz_max_norm : ‖z_max‖ = r := by dsimp [z_max, r, R]; rw [norm_inv, one_div]
  have h1_zmax_ne : 1 - z_max ≠ 0 := sub_ne_zero.mpr fun h => by
    have : ‖z_max‖ = 1 := by rw [← h, norm_one]
    linarith
  have hρ_max_ne0 : ρ_max.val ≠ 0 := fun h => by
    have := ρ_max.property.1; rw [h, Complex.zero_re] at this; linarith
  let P : Finset CriticalStripZero := {ρ_max, criticalStripZeroConj ρ_max}
  obtain ⟨t₀, M_tail, ht₀_pos, ht₀_le_half, hM_tail_nn, htail_prop⟩ :=
    exists_liSpectralTail_bound_along_ray ρ_max hR_gt1
  let z_fn : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z_max
  have htend_G : Tendsto (fun t : ℝ => (t : ℂ) * liGeneratingSeries (z_fn t))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0_squeeze : Tendsto (fun t : ℝ => t * max C_G 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t * max C_G 0) := continuous_id.mul continuous_const
      simpa using hc.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0_squeeze
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hzt_lt : ‖z_fn t‖ < r := by
      dsimp only [z_fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t_pos.le, hz_max_norm]
      nlinarith [ht.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left (le_trans (hG_bound (z_fn t) hzt_lt) (le_max_left _ _)) ht.1.le
  let tail_val : ℝ → ℂ := fun t =>
    ∑' ρ : CriticalStripZero, if ρ ∈ P then (0 : ℂ) else liSpectralTerm ρ (z_fn t)
  have htend_tail : Tendsto (fun t : ℝ => (t : ℂ) * tail_val t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0_squeeze : Tendsto (fun t : ℝ => t * M_tail) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t * M_tail) := continuous_id.mul continuous_const
      simpa using hc.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0_squeeze
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left (htail_prop t ht.1 ht.2.le).2 ht.1.le
  let Res : ℂ := (zetaZeroOrder ρ_max.val : ℂ) * (z_max / (1 - z_max)) * ρ_max.val⁻¹
  have hRes_ne : Res ≠ 0 := by
    dsimp only [Res]
    have hord_pos := zetaZeroOrder_pos_of_zero ρ_max.property.1 ρ_max.property.2.1 ρ_max.property.2.2
    have hord_ne : (zetaZeroOrder ρ_max.val : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hord_pos)
    exact mul_ne_zero (mul_ne_zero hord_ne (div_ne_zero hz_max_ne h1_zmax_ne))
      (inv_ne_zero hρ_max_ne0)
  have hD_max : ∀ t : ℝ, ((1 - z_fn t) * ρ_max.val + z_fn t) = (t : ℂ) * ρ_max.val := fun t => by
    change liDenom ρ_max.val (z_fn t) = _
    rw [liDenom_eq_mul_one_sub_liOrb hρ_max_ne0 (z_fn t)]
    dsimp only [z_fn, z_max]
    have hmul : liOrb ρ_max.val * (((1 - t : ℝ) : ℂ) * (liOrb ρ_max.val)⁻¹) =
        ((1 - t : ℝ) : ℂ) := by
      rw [mul_left_comm, mul_inv_cancel₀ hli_max_ne, mul_one]
    rw [hmul]; push_cast; ring
  have htend_zfn : Tendsto z_fn (𝓝[>] (0 : ℝ)) (𝓝 z_max) := by
    have hc : Continuous z_fn :=
      (Complex.continuous_ofReal.comp ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub
        continuous_id)).mul continuous_const
    simpa [z_fn] using hc.continuousAt (x := 0).tendsto.mono_left nhdsWithin_le_nhds
  have htend_K : Tendsto (fun t : ℝ => (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((zetaZeroOrder ρ_max.val : ℂ) * (z_max / (1 - z_max)))) :=
    tendsto_const_nhds.mul (htend_zfn.div (tendsto_const_nhds.sub htend_zfn) h1_zmax_ne)
  have htend_P : Tendsto (fun t : ℝ => (t : ℂ) * ∑ ρ ∈ P, liSpectralTerm ρ (z_fn t))
      (𝓝[>] (0 : ℝ)) (𝓝 Res) := by
    by_cases hconj_eq : criticalStripZeroConj ρ_max = ρ_max
    · have hP_eq : P = {ρ_max} := by
        dsimp only [P]; rw [hconj_eq, Finset.pair_eq_singleton]
      have hval_conj : starRingEnd ℂ ρ_max.val = ρ_max.val :=
        congrArg Subtype.val hconj_eq
      have hev_P : (fun t : ℝ => (t : ℂ) * ∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t : ℝ => (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) * ρ_max.val⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        rw [hP_eq, Finset.sum_singleton]
        unfold liSpectralTerm
        rw [hval_conj, hD_max t]
        field_simp [ht_ne, hρ_max_ne0]
        ring
      exact (htend_K.mul tendsto_const_nhds).congr' hev_P.symm
    · have hne_max : ρ_max ≠ criticalStripZeroConj ρ_max := Ne.symm hconj_eq
      have hval_ne : starRingEnd ℂ ρ_max.val ≠ ρ_max.val := fun h =>
        hconj_eq (Subtype.ext h)
      have hcρ_ne0 : starRingEnd ℂ ρ_max.val ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).mpr hρ_max_ne0
      have hD_cmax_ne : (1 - z_max) * starRingEnd ℂ ρ_max.val + z_max ≠ 0 := by
        change liDenom (starRingEnd ℂ ρ_max.val) z_max ≠ 0
        rw [liDenom_eq_mul_one_sub_liOrb hcρ_ne0 z_max]
        refine mul_ne_zero hcρ_ne0 (sub_ne_zero.mpr fun h1 => hval_ne ?_)
        have hli_eq : liOrb (starRingEnd ℂ ρ_max.val) = liOrb ρ_max.val := by
          have hm := congrArg (· * liOrb ρ_max.val) h1.symm
          dsimp only [z_max] at hm
          rw [one_mul, mul_assoc, inv_mul_cancel₀ hli_max_ne, mul_one] at hm
          exact hm
        unfold liOrb at hli_eq
        exact inv_injective (by linear_combination -hli_eq)
      have hord_conj : zetaZeroOrder (criticalStripZeroConj ρ_max).val = zetaZeroOrder ρ_max.val :=
        zetaZeroOrder_conj ρ_max.val
      have hconj_conj : starRingEnd ℂ (criticalStripZeroConj ρ_max).val = ρ_max.val :=
        Complex.conj_conj ρ_max.val
      have hev_P : (fun t : ℝ => (t : ℂ) * ∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t : ℝ => (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
            (ρ_max.val⁻¹ + (t : ℂ) * ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        dsimp only [P]
        rw [Finset.sum_pair hne_max]
        unfold liSpectralTerm
        rw [hord_conj, hconj_conj]
        change (t : ℂ) *
          ((zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
            (((1 - z_fn t) * ρ_max.val + z_fn t)⁻¹ +
              ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹) / 2 +
           (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
            (((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹ +
              ((1 - z_fn t) * ρ_max.val + z_fn t)⁻¹) / 2) = _
        rw [hD_max t]
        have hinv_t : (t : ℂ) * ((t : ℂ) * ρ_max.val)⁻¹ = ρ_max.val⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
        calc (t : ℂ) *
              ((zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
                (((t : ℂ) * ρ_max.val)⁻¹ +
                  ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹) / 2 +
               (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
                (((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹ +
                  ((t : ℂ) * ρ_max.val)⁻¹) / 2)
            = (zetaZeroOrder ρ_max.val : ℂ) * (z_fn t / (1 - z_fn t)) *
                ((t : ℂ) * ((t : ℂ) * ρ_max.val)⁻¹ +
                  (t : ℂ) * ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹) := by ring
          _ = _ := by rw [hinv_t]
      have htend_t0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa using Complex.continuous_ofReal.continuousAt (x := 0).tendsto.mono_left
          nhdsWithin_le_nhds
      have htend_cD : Tendsto
          (fun t : ℝ => ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (((1 - z_max) * starRingEnd ℂ ρ_max.val + z_max)⁻¹)) :=
        (((tendsto_const_nhds.sub htend_zfn).mul tendsto_const_nhds).add htend_zfn).inv₀ hD_cmax_ne
      have htend_inner : Tendsto
          (fun t : ℝ => ρ_max.val⁻¹ +
            (t : ℂ) * ((1 - z_fn t) * starRingEnd ℂ ρ_max.val + z_fn t)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 ρ_max.val⁻¹) := by
        have h := (tendsto_const_nhds (x := ρ_max.val⁻¹)).add (htend_t0.mul htend_cD)
        simpa using h
      exact (htend_K.mul htend_inner).congr' hev_P.symm
  have hev_split :
      (fun t : ℝ => (t : ℂ) * liGeneratingSeries (z_fn t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => (t : ℂ) * (∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) + (t : ℂ) * tail_val t := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hzt_lt : ‖z_fn t‖ < 1 / R := by
      dsimp only [z_fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t_pos.le, hz_max_norm]
      nlinarith [ht.1]
    have hgen_eq := (liGeneratingSeries_eq_liSpectralSeries hR1 hR_bound hzt_lt).2
    have hsum_spec : Summable (fun ρ : CriticalStripZero => liSpectralTerm ρ (z_fn t)) :=
      (htail_prop t ht.1 ht.2.le).1
    have hP_sum : Summable (fun ρ : CriticalStripZero =>
        if ρ ∈ P then liSpectralTerm ρ (z_fn t) else 0) :=
      summable_of_ne_finset_zero (s := P) fun ρ hρ => by simp only [hρ, ↓reduceIte]
    have htail_sum : Summable (fun ρ : CriticalStripZero =>
        if ρ ∈ P then (0 : ℂ) else liSpectralTerm ρ (z_fn t)) := by
      refine (hsum_spec.sub hP_sum).congr fun ρ => ?_
      by_cases hP : ρ ∈ P <;> simp only [hP, ↓reduceIte, sub_self, sub_zero]
    have htsum_P : (∑' ρ : CriticalStripZero,
        if ρ ∈ P then liSpectralTerm ρ (z_fn t) else 0) =
        ∑ ρ ∈ P, liSpectralTerm ρ (z_fn t) := by
      rw [tsum_eq_sum (s := P) (fun ρ hρ => by simp only [hρ, ↓reduceIte])]
      exact Finset.sum_congr rfl fun ρ hρ => by simp only [hρ, ↓reduceIte]
    have hspec_split : liSpectralSeries (z_fn t) =
        (∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) + tail_val t := by
      unfold liSpectralSeries
      have hpoint : (fun ρ : CriticalStripZero => liSpectralTerm ρ (z_fn t)) =
          fun ρ => (if ρ ∈ P then liSpectralTerm ρ (z_fn t) else 0) +
            (if ρ ∈ P then (0 : ℂ) else liSpectralTerm ρ (z_fn t)) := by
        ext ρ; by_cases hP : ρ ∈ P <;> simp only [hP, ↓reduceIte, add_zero, zero_add]
      calc (∑' ρ : CriticalStripZero, liSpectralTerm ρ (z_fn t))
          = ∑' ρ : CriticalStripZero,
              ((if ρ ∈ P then liSpectralTerm ρ (z_fn t) else 0) +
               (if ρ ∈ P then (0 : ℂ) else liSpectralTerm ρ (z_fn t))) := by
            refine tsum_congr fun ρ => congrFun hpoint ρ
        _ = (∑' ρ : CriticalStripZero, if ρ ∈ P then liSpectralTerm ρ (z_fn t) else 0) +
              tail_val t := hP_sum.tsum_add htail_sum
        _ = (∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) + tail_val t := by rw [htsum_P]
    rw [hgen_eq, hspec_split, mul_add]
  have htend_rhs : Tendsto
      (fun t : ℝ => (t : ℂ) * (∑ ρ ∈ P, liSpectralTerm ρ (z_fn t)) + (t : ℂ) * tail_val t)
      (𝓝[>] (0 : ℝ)) (𝓝 Res) := by
    simpa using htend_P.add htend_tail
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have h0_eq_Res : (0 : ℂ) = Res :=
    tendsto_nhds_unique htend_G (htend_rhs.congr' hev_split.symm)
  exact hRes_ne h0_eq_Res.symm

/-- **THE COMPLETE, 100% UNCONDITIONAL LI (1997) / BOMBIERI–LAGARIAS (1999) EQUIVALENCE IN LEAN 4:**
`_root_.RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n`
Proved with ZERO extra hypotheses and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only! -/
theorem riemannHypothesis_iff_exactLiCoeff_nonneg :
    _root_.RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n :=
  ⟨fun hRH n _ => exactLiCoeff_nonneg_of_riemannHypothesis hRH n,
   riemannHypothesis_of_exactLiCoeff_nonneg⟩

/-- **UNCONDITIONAL THREE-WAY GRAND EQUIVALENCE (RH ↔ WEIL 1952 POSITIVITY ↔ LI 1997 POSITIVITY):** -/
theorem riemannHypothesis_weil_li_unconditional_equivalences :
    (_root_.RiemannHypothesis ↔ ExactPaleyWienerWeilPositivity) ∧
    (_root_.RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n) ∧
    (ExactPaleyWienerWeilPositivity ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n) :=
  ⟨riemannHypothesis_iff_exactPaleyWienerWeilPositivity,
   riemannHypothesis_iff_exactLiCoeff_nonneg,
   riemannHypothesis_iff_exactPaleyWienerWeilPositivity.symm.trans
     riemannHypothesis_iff_exactLiCoeff_nonneg⟩

end GeometricSingularityLoop
