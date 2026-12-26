module

public import GeometricSingularityLoop.WeilPositivityTranslationLaplaceBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Existence of a Maximal-Real-Part Off-Line Zero on a Horizontal Line:**
Given any critical-strip zero `ρ₀` with `1 / 2 < ρ₀.re`, the finite set of critical-strip zeros
sharing its imaginary part `Im(ρ) = Im(ρ₀)` contains a zero `ρ_max` with maximal real part. -/
theorem exists_max_re_criticalStripZero_on_im_line
    (ρ₀ : CriticalStripZero) (hre₀ : (1 / 2 : ℝ) < ρ₀.val.re) :
    ∃ ρ_max : CriticalStripZero,
      (1 / 2 : ℝ) < ρ_max.val.re ∧
      ∀ ρ : CriticalStripZero, ρ.val.im = ρ_max.val.im → ρ.val.re ≤ ρ_max.val.re := by
  classical
  let n₀ : ℕ := Nat.floor |ρ₀.val.im|
  let H : Finset ℂ := (unitBandZeros n₀).filter (fun ρ => ρ.im = ρ₀.val.im)
  have hρ₀_mem : ρ₀.val ∈ H := by
    refine Finset.mem_filter.mpr ⟨(mem_unitBandZeros_iff n₀ ρ₀.val).mpr ?_, rfl⟩
    exact ⟨ρ₀.property.1, ρ₀.property.2.1, Nat.floor_le (abs_nonneg _),
      Nat.lt_floor_add_one _, ρ₀.property.2.2⟩
  obtain ⟨z_max, hz_mem, hz_max⟩ := Finset.exists_max_image H Complex.re ⟨ρ₀.val, hρ₀_mem⟩
  rcases Finset.mem_filter.mp hz_mem with ⟨hz_band, hz_im⟩
  rcases (mem_unitBandZeros_iff n₀ z_max).mp hz_band with ⟨hz0, hz1, _, _, hzz⟩
  let ρ_max : CriticalStripZero := ⟨z_max, hz0, hz1, hzz⟩
  refine ⟨ρ_max, lt_of_lt_of_le hre₀ (hz_max ρ₀.val hρ₀_mem), fun ρ hρ_im => ?_⟩
  have hρ_mem : ρ.val ∈ H := by
    refine Finset.mem_filter.mpr ⟨(mem_unitBandZeros_iff n₀ ρ.val).mpr ?_, ?_⟩
    · have him_eq : ρ.val.im = ρ₀.val.im := hρ_im.trans hz_im
      rw [him_eq]
      exact ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
        Nat.lt_floor_add_one _, ρ.property.2.2⟩
    · exact hρ_im.trans hz_im
  exact hz_max ρ.val hρ_mem

/-- **Pole-Free Convex Horizontal Half-Strip & Uniform Separation for a Maximal-Real-Part Zero:**
For any `ρ_max : CriticalStripZero` with maximal real part on its horizontal line, there exist
`ε > 0` and `d_sep > 0` such that:
1. The open horizontal half-strip `U := {w : ℂ | ρ_max.re - 1/2 < w.re ∧ |w.im - ρ_max.im| < ε}`
   contains NO pole `ρ - 1/2` of `weilSpectralResolvent`.
2. Every critical-strip zero `ρ ≠ ρ_max` satisfies `d_sep ≤ ‖ρ - ρ_max‖`. -/
theorem exists_poleFree_corridor_and_sep
    (ρ_max : CriticalStripZero)
    (hmax : ∀ ρ : CriticalStripZero, ρ.val.im = ρ_max.val.im → ρ.val.re ≤ ρ_max.val.re) :
    ∃ (ε d_sep : ℝ), 0 < ε ∧ 0 < d_sep ∧
      (∀ (w : ℂ), ρ_max.val.re - 1 / 2 < w.re → |w.im - ρ_max.val.im| < ε →
        ∀ ρ : CriticalStripZero, w ≠ ρ.val - (1 / 2 : ℂ)) ∧
      (∀ ρ : CriticalStripZero, ρ ≠ ρ_max → d_sep ≤ ‖ρ.val - ρ_max.val‖) := by
  classical
  let N : ℕ := Nat.floor |ρ_max.val.im| + 2
  let B : Finset ℂ := (Finset.range N).biUnion unitBandZeros
  have hB_cover : ∀ ρ : CriticalStripZero, |ρ.val.im - ρ_max.val.im| < 1 → ρ.val ∈ B := by
    intro ρ him
    have h1 : |ρ.val.im| < |ρ_max.val.im| + 1 := by
      have htri : |ρ.val.im| - |ρ_max.val.im| ≤ |ρ.val.im - ρ_max.val.im| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    have h2 : |ρ.val.im| < (N : ℝ) := by
      have hfl : |ρ_max.val.im| < (Nat.floor |ρ_max.val.im| : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [N]; push_cast; linarith
    have hlt_N : Nat.floor |ρ.val.im| < N := by
      have hle : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      exact_mod_cast lt_of_le_of_lt hle h2
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  let B_off : Finset ℂ := B.filter (fun z => z.im ≠ ρ_max.val.im)
  let B_other : Finset ℂ := B.filter (fun z => z ≠ ρ_max.val)
  let ε : ℝ :=
    if h : B_off.Nonempty then min 1 (B_off.inf' h (fun z => |z.im - ρ_max.val.im|)) else 1
  let d_sep : ℝ :=
    if h : B_other.Nonempty then min 1 (B_other.inf' h (fun z => ‖z - ρ_max.val‖)) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro z hz
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
    · exact zero_lt_one
  have hd_pos : 0 < d_sep := by
    dsimp only [d_sep]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
    · exact zero_lt_one
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]; split_ifs with h; exact min_le_left _ _; exact le_rfl
  have hd_le_one : d_sep ≤ 1 := by
    dsimp only [d_sep]; split_ifs with h; exact min_le_left _ _; exact le_rfl
  refine ⟨ε, d_sep, hε_pos, hd_pos, ?_, ?_⟩
  · intro w hw_re hw_im ρ heq
    have hw_im_eq : w.im = ρ.val.im := by
      have := congrArg Complex.im heq
      simpa [Complex.sub_im] using this
    have hw_re_eq : w.re = ρ.val.re - 1 / 2 := by
      have := congrArg Complex.re heq
      simpa [Complex.sub_re] using this
    rw [hw_im_eq] at hw_im
    have hρ_in_B : ρ.val ∈ B := hB_cover ρ (lt_of_lt_of_le hw_im hε_le_one)
    have hρ_im_eq : ρ.val.im = ρ_max.val.im := by
      by_contra hne
      have hmem_off : ρ.val ∈ B_off := Finset.mem_filter.mpr ⟨hρ_in_B, hne⟩
      have hne_off : B_off.Nonempty := ⟨ρ.val, hmem_off⟩
      have hε_le : ε ≤ |ρ.val.im - ρ_max.val.im| := by
        dsimp only [ε]
        rw [dite_eq_left hne_off]
        exact le_trans (min_le_right _ _) (Finset.inf'_le (fun z => |z.im - ρ_max.val.im|) hmem_off)
      linarith
    have hle_max := hmax ρ hρ_im_eq
    linarith
  · intro ρ hρ_ne
    by_cases him : |ρ.val.im - ρ_max.val.im| < 1
    · have hρ_in_B : ρ.val ∈ B := hB_cover ρ him
      have hval_ne : ρ.val ≠ ρ_max.val := fun h => hρ_ne (Subtype.ext h)
      have hmem_other : ρ.val ∈ B_other := Finset.mem_filter.mpr ⟨hρ_in_B, hval_ne⟩
      have hne_other : B_other.Nonempty := ⟨ρ.val, hmem_other⟩
      dsimp only [d_sep]
      rw [dite_eq_left hne_other]
      exact le_trans (min_le_right _ _) (Finset.inf'_le (fun z => ‖z - ρ_max.val‖) hmem_other)
    · have him_ge : 1 ≤ |ρ.val.im - ρ_max.val.im| := not_lt.mp him
      have him_le_norm : |ρ.val.im - ρ_max.val.im| ≤ ‖ρ.val - ρ_max.val‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (ρ.val - ρ_max.val)
      linarith

/-- **Holomorphicity of the Spectral Resolvent `weilSpectralResolvent pw` on Any Pole-Free Set:** -/
theorem differentiableOn_weilSpectralResolvent_of_poleFree
    (pw : PaleyWienerTestFunction) {U : Set ℂ}
    (hpoleFree : ∀ w ∈ U, ∀ ρ : CriticalStripZero, w ≠ ρ.val - (1 / 2 : ℂ)) :
    DifferentiableOn ℂ (weilSpectralResolvent pw) U := by
  classical
  intro z hz
  -- Every critical-strip zero within vertical distance `1` of `z` lies in a finite set `B_z`
  let N : ℕ := Nat.floor |z.im| + 2
  let B_z : Finset ℂ := (Finset.range N).biUnion unitBandZeros
  have hBz_cover : ∀ ρ : CriticalStripZero, |ρ.val.im - z.im| < 1 → ρ.val ∈ B_z := by
    intro ρ him
    have h1 : |ρ.val.im| < |z.im| + 1 := by
      have htri : |ρ.val.im| - |z.im| ≤ |ρ.val.im - z.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h2 : |ρ.val.im| < (N : ℝ) := by
      have hfl : |z.im| < (Nat.floor |z.im| : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [N]; push_cast; linarith
    have hlt_N : Nat.floor |ρ.val.im| < N := by
      have hle : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      exact_mod_cast lt_of_le_of_lt hle h2
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  -- Every `u ∈ B_z` is a critical-strip zero, hence `z ≠ u - 1/2`
  have hBz_ne : ∀ u ∈ B_z, z ≠ u - (1 / 2 : ℂ) := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨k, _, huk⟩
    rcases (mem_unitBandZeros_iff k u).mp huk with ⟨h0, h1, _, _, hzu⟩
    exact hpoleFree z hz ⟨u, h0, h1, hzu⟩
  let r : ℝ :=
    if h : B_z.Nonempty then min (1 / 2) (B_z.inf' h (fun u => ‖z - (u - (1 / 2 : ℂ))‖) / 2)
    else 1 / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with h
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro u hu
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hBz_ne u hu))
    · norm_num
  have hr_le_half : r ≤ 1 / 2 := by
    dsimp only [r]; split_ifs with h; exact min_le_left _ _; exact le_rfl
  -- For all `w ∈ Metric.ball z r` and all `ρ : CriticalStripZero`, `r ≤ ‖w - (ρ - 1/2)‖`
  have hdist_ge : ∀ w ∈ Metric.ball z r, ∀ ρ : CriticalStripZero,
      r ≤ ‖w - (ρ.val - (1 / 2 : ℂ))‖ := by
    intro w hw ρ
    have hwz : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    by_cases him : |ρ.val.im - z.im| < 1
    · have hρB : ρ.val ∈ B_z := hBz_cover ρ him
      have hneB : B_z.Nonempty := ⟨ρ.val, hρB⟩
      have h2r : 2 * r ≤ ‖z - (ρ.val - (1 / 2 : ℂ))‖ := by
        dsimp only [r]
        rw [dite_eq_left hneB]
        have h1 : min (1 / 2 : ℝ) (B_z.inf' hneB (fun u => ‖z - (u - (1 / 2 : ℂ))‖) / 2) ≤
            B_z.inf' hneB (fun u => ‖z - (u - (1 / 2 : ℂ))‖) / 2 := min_le_right _ _
        have h2 : B_z.inf' hneB (fun u => ‖z - (u - (1 / 2 : ℂ))‖) ≤
            ‖z - (ρ.val - (1 / 2 : ℂ))‖ := Finset.inf'_le _ hρB
        linarith
      have htri : ‖z - (ρ.val - (1 / 2 : ℂ))‖ ≤ ‖z - w‖ + ‖w - (ρ.val - (1 / 2 : ℂ))‖ := by
        have heq : z - (ρ.val - (1 / 2 : ℂ)) = (z - w) + (w - (ρ.val - (1 / 2 : ℂ))) := by ring
        rw [heq]; exact norm_add_le _ _
      rw [norm_sub_rev z w] at htri
      linarith
    · have him_ge : 1 ≤ |ρ.val.im - z.im| := not_lt.mp him
      have hwz_im : |w.im - z.im| < r :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)) hwz
      have htri_im : |ρ.val.im - z.im| ≤ |w.im - z.im| + |w.im - ρ.val.im| := by
        have heq : ρ.val.im - z.im = (w.im - z.im) - (w.im - ρ.val.im) := by ring
        rw [heq]
        exact abs_sub _ _
      have him_le_norm : |w.im - ρ.val.im| ≤ ‖w - (ρ.val - (1 / 2 : ℂ))‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - (ρ.val - (1 / 2 : ℂ)))
      linarith
  have hdiff_ball : DifferentiableOn ℂ (weilSpectralResolvent pw) (Metric.ball z r) := by
    unfold weilSpectralResolvent
    refine differentiableOn_tsum_of_summable_norm
      ((summable_norm_weilSpectralCoeff pw).mul_left r⁻¹) ?_ Metric.isOpen_ball ?_
    · intro ρ w hw
      have hne : w - (ρ.val - (1 / 2 : ℂ)) ≠ 0 := by
        intro h0
        have hle := hdist_ge w hw ρ
        rw [h0, norm_zero] at hle
        linarith
      exact ((differentiableAt_const _).div
        ((differentiableAt_id (x := w)).sub (differentiableAt_const _)) hne).differentiableWithinAt
    · intro ρ w hw
      rw [norm_div]
      have hle := hdist_ge w hw ρ
      calc ‖weilSpectralCoeff pw ρ‖ / ‖w - (ρ.val - (1 / 2 : ℂ))‖
          ≤ ‖weilSpectralCoeff pw ρ‖ / r :=
            div_le_div_of_nonneg_left (norm_nonneg _) hr_pos hle
        _ = r⁻¹ * ‖weilSpectralCoeff pw ρ‖ := by rw [div_eq_inv_mul]
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

/-- **Strict Positivity of the Spectral Coefficient `weilSpectralCoeff pw0 ρ` for a Modulated Bump:** -/
theorem norm_weilSpectralCoeff_modulatedBump_pos (ρ : CriticalStripZero) :
    let pw0 := (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate
      (-ρ.val.im)
    0 < ‖weilSpectralCoeff pw0 ρ‖ := by
  dsimp only
  let pw0 := (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate
    (-ρ.val.im)
  have hord_pos : 0 < zetaZeroOrder ρ.val :=
    zetaZeroOrder_pos_of_zero ρ.property.1 ρ.property.2.1 ρ.property.2.2
  have hspec_eq : criticalStripToSpectral ρ.val =
      (ρ.val.im : ℂ) + ((-(ρ.val.re - 1 / 2) : ℝ) : ℂ) * Complex.I := by
    unfold criticalStripToSpectral
    apply Complex.ext
    · simp [div_I]
    · simp [div_I]
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.val.im (-(ρ.val.re - 1 / 2))
    (1 / 2) 1 (by norm_num) (by norm_num)
  have hre_pos : 0 < (loopMellinFourierTransform pw0.selfConvolveUnconditional.f
      (criticalStripToSpectral ρ.val)).re := by
    rw [hspec_eq]
    exact hpos.1
  have htr_ne : loopMellinFourierTransform pw0.selfConvolveUnconditional.f
      (criticalStripToSpectral ρ.val) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
  have hord_ne : (zetaZeroOrder ρ.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hord_pos)
  exact norm_pos_iff.mpr (mul_ne_zero hord_ne htr_ne)

/-- **FULL 100% UNCONDITIONAL CONVERSE OF WEIL'S 1952 POSITIVITY CRITERION:**
`ExactPaleyWienerWeilPositivity → _root_.RiemannHypothesis` (34th exported `_root_.RiemannHypothesis`
closure theorem — requires ONLY `ExactPaleyWienerWeilPositivity`, with ZERO explicit-formula,
contour, Hadamard, or residual-bound hypotheses!). -/
theorem riemannHypothesis_of_exactPaleyWienerWeilPositivity
    (hWeilPos : ExactPaleyWienerWeilPositivity) : _root_.RiemannHypothesis := by
  classical
  -- Reduce to showing every critical-strip zero has `ρ.re = 1/2`
  intro s hs hnt hne1
  have h0 : 0 < s.re := by
    by_contra hle
    have hre_le : s.re ≤ 0 := not_lt.mp hle
    have hnot_even : ∀ n : ℕ, s ≠ -2 * ((n : ℂ) + 1) := not_exists.mp hnt
    -- Use functional equation & Euler product non-vanishing on `Re ≥ 1`
    have hs0 : s ≠ 0 := fun h => by
      subst h
      have h0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
      exact h0_ne hs
    have h1s_re : 1 ≤ (1 - s).re := by simp; linarith
    have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
    have hz1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re
    have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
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
    | zero =>
      have : s = 0 := by simpa using hm
      exact hs0 this
    | succ k =>
      apply hnot_even k
      rw [hm]; push_cast; ring
  have h1 : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs
  -- Now assume for contradiction that `s.re ≠ 1/2`, hence obtain a critical-strip zero with `re > 1/2`
  by_contra hne_half
  have hex_gt : ∃ ρ₀ : CriticalStripZero, (1 / 2 : ℝ) < ρ₀.val.re := by
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · refine ⟨criticalStripZeroReflect ⟨s, h0, h1, hs⟩, ?_⟩
      dsimp only [criticalStripZeroReflect, Equiv.coe_fn_mk]
      simp; linarith
    · exact ⟨⟨s, h0, h1, hs⟩, hgt⟩
  obtain ⟨ρ₀, hρ₀_gt⟩ := hex_gt
  obtain ⟨ρ_max, hmax_gt, hmax_line⟩ := exists_max_re_criticalStripZero_on_im_line ρ₀ hρ₀_gt
  obtain ⟨ε, d_sep, hε_pos, hd_pos, hcorridor, hsep⟩ :=
    exists_poleFree_corridor_and_sep ρ_max hmax_line
  let w_max : ℂ := ρ_max.val - (1 / 2 : ℂ)
  have hw_max_re : 0 < w_max.re := by
    dsimp only [w_max]; simp; linarith
  have hw_max_im : w_max.im = ρ_max.val.im := by
    dsimp only [w_max]; simp
  -- Define the open convex pole-free horizontal corridor `U`
  let U : Set ℂ := {w : ℂ | w_max.re < w.re ∧ |w.im - w_max.im| < ε}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const)
  have hU_convex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : a * w_max.re + b * w_max.re = w_max.re := by linear_combination w_max.re * hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hy.1]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1]; simp [hx.1]
        · linarith [mul_lt_mul_of_pos_left hx.1 ha_pos, mul_lt_mul_of_pos_left hy.1 hb_pos]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hsub : a * x.im + b * y.im - w_max.im =
          a * (x.im - w_max.im) + b * (y.im - w_max.im) := by
        linear_combination w_max.im * hab
      rw [hsub]
      calc |a * (x.im - w_max.im) + b * (y.im - w_max.im)|
          ≤ |a * (x.im - w_max.im)| + |b * (y.im - w_max.im)| := abs_add_le _ _
        _ = a * |x.im - w_max.im| + b * |y.im - w_max.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * ε + b * ε := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              rw [hb1]; simp [hy.2]
            · rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have ha1 : a = 1 := by linarith
                rw [ha1]; simp [hx.2]
              · linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_lt_mul_of_pos_left hy.2 hb_pos]
        _ = ε := by linear_combination ε * hab
  have hU_sub_pos : U ⊆ {w : ℂ | 0 < w.re} := fun w hw => lt_trans hw_max_re hw.1
  have hU_poleFree : ∀ w ∈ U, ∀ ρ : CriticalStripZero, w ≠ ρ.val - (1 / 2 : ℂ) := fun w hw ρ =>
    hcorridor w (by simpa [w_max] using hw.1) (by simpa [hw_max_im] using hw.2) ρ
  -- Choose the modulated bump `pw0` peaking positively at `ρ_max`
  let pw0 : PaleyWienerTestFunction :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ_max.val.im)
  have ha_pos : 0 < ‖weilSpectralCoeff pw0 ρ_max‖ := norm_weilSpectralCoeff_modulatedBump_pos ρ_max
  -- Both `weilCorrLaplace pw0` and `weilSpectralResolvent pw0` are holomorphic on `U` and agree near `2 + i w_max.im`
  have hL_an : AnalyticOnNhd ℂ (weilCorrLaplace pw0) U :=
    ((differentiableOn_weilCorrLaplace hWeilPos pw0).mono hU_sub_pos).analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ (weilSpectralResolvent pw0) U :=
    (differentiableOn_weilSpectralResolvent_of_poleFree pw0 hU_poleFree).analyticOnNhd hU_open
  let w₂ : ℂ := (2 : ℂ) + (w_max.im : ℂ) * Complex.I
  have hw₂_mem : w₂ ∈ U := by
    refine ⟨?_, ?_⟩
    · dsimp only [w₂, w_max]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_re,
        Complex.div_ofNat_re, Complex.one_re]
      linarith [ρ_max.property.2.1]
    · dsimp only [w₂]; simp [hε_pos]
  have hev_eq : weilCorrLaplace pw0 =ᶠ[𝓝 w₂] weilSpectralResolvent pw0 := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hw₂_gt1 : (1 : ℝ) < w₂.re := by dsimp only [w₂]; simp
    filter_upwards [hopen1.mem_nhds hw₂_gt1] with w hw
    exact weilCorrLaplace_eq_weilSpectralResolvent pw0 hw
  have heq_on_U : ∀ w ∈ U, weilCorrLaplace pw0 w = weilSpectralResolvent pw0 w :=
    fun w hw => hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_convex.isPreconnected hw₂_mem hev_eq hw
  -- Uniform bounds on `weilCorrLaplace pw0 (w_max + δ)` and the non-`ρ_max` remainder on `0 < δ ≤ d_sep / 2`
  let M₀ : ℝ := (weilTranslationCorr pw0 0).re
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; rw [weilTranslationCorr_zero]; exact hWeilPos pw0
  let S_coeff : ℝ := ∑' ρ : CriticalStripZero, ‖weilSpectralCoeff pw0 ρ‖
  have hS_nn : 0 ≤ S_coeff := tsum_nonneg fun _ => norm_nonneg _
  let M_rem : ℝ := (2 / d_sep) * S_coeff
  have hM_rem_nn : 0 ≤ M_rem := by dsimp only [M_rem]; positivity
  -- Choose ONE explicit `δ > 0` small enough to trigger an immediate norm contradiction
  let B_tot : ℝ := M₀ / w_max.re + M_rem + 1
  have hB_tot_pos : 0 < B_tot := by dsimp only [B_tot]; positivity
  let δ : ℝ := min (d_sep / 2) (‖weilSpectralCoeff pw0 ρ_max‖ / (2 * B_tot))
  have hδ_pos : 0 < δ := lt_min (half_pos hd_pos) (div_pos ha_pos (by positivity))
  have hδ_le_half_d : δ ≤ d_sep / 2 := min_le_left _ _
  have hδ_le_ratio : δ ≤ ‖weilSpectralCoeff pw0 ρ_max‖ / (2 * B_tot) := min_le_right _ _
  let w : ℂ := w_max + (δ : ℂ)
  have hw_mem : w ∈ U := by
    refine ⟨?_, ?_⟩
    · dsimp only [w]; simp [hδ_pos]
    · dsimp only [w]; simp [hε_pos]
  -- 1. Uniform upper bound on `‖weilCorrLaplace pw0 w‖ ≤ M₀ / w_max.re`
  have hL_bound : ‖weilCorrLaplace pw0 w‖ ≤ M₀ / w_max.re := by
    have hdom_int : IntegrableOn (fun t : ℝ => M₀ * Real.exp (-w_max.re * t)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -w_max.re) (by linarith) 0).const_mul M₀
    have hle_int : ‖weilCorrLaplace pw0 w‖ ≤
        ∫ t : ℝ in Ioi (0 : ℝ), M₀ * Real.exp (-w_max.re * t) := by
      unfold weilCorrLaplace
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      have hnorm_int : IntegrableOn
          (fun t : ℝ => ‖weilTranslationCorr pw0 t * Complex.exp (-w * (t : ℂ))‖)
          (Ioi (0 : ℝ)) volume := by
        refine hdom_int.mono' (((continuous_weilTranslationCorr pw0).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp]
        have hre : (-w * (t : ℂ)).re = -(w_max.re + δ) * t := by
          dsimp only [w]; simp [Complex.mul_re]
        rw [hre]
        exact mul_le_mul (norm_weilTranslationCorr_le_of_weilPositivity hWeilPos pw0 t)
          (Real.exp_le_exp.mpr (by nlinarith [ht.out])) (Real.exp_pos _).le hM₀_nn
      refine MeasureTheory.integral_mono_ae hnorm_int hdom_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-w * (t : ℂ)).re = -(w_max.re + δ) * t := by
        dsimp only [w]; simp [Complex.mul_re]
      rw [hre]
      exact mul_le_mul (norm_weilTranslationCorr_le_of_weilPositivity hWeilPos pw0 t)
        (Real.exp_le_exp.mpr (by nlinarith [ht.out])) (Real.exp_pos _).le hM₀_nn
    have heval : (∫ t : ℝ in Ioi (0 : ℝ), M₀ * Real.exp (-w_max.re * t)) = M₀ / w_max.re := by
      rw [MeasureTheory.integral_const_mul,
          integral_exp_mul_Ioi (a := -w_max.re) (by linarith) 0]
      simp [div_eq_mul_inv]
    linarith
  -- 2. Split `weilSpectralResolvent pw0 w = weilSpectralCoeff pw0 ρ_max / δ + rem`
  let f_term : CriticalStripZero → ℂ := fun ρ =>
    weilSpectralCoeff pw0 ρ / (w - (ρ.val - (1 / 2 : ℂ)))
  have hden_ge : ∀ ρ : CriticalStripZero, ρ ≠ ρ_max → d_sep / 2 ≤ ‖w - (ρ.val - (1 / 2 : ℂ))‖ := by
    intro ρ hne
    have hsep_ρ := hsep ρ hne
    have htri : ‖ρ.val - ρ_max.val‖ ≤ ‖w - (ρ.val - (1 / 2 : ℂ))‖ + ‖(δ : ℂ)‖ := by
      have heq : ρ.val - ρ_max.val = -(w - (ρ.val - (1 / 2 : ℂ))) + (δ : ℂ) := by
        dsimp only [w, w_max]; ring
      rw [heq]
      calc ‖-(w - (ρ.val - (1 / 2 : ℂ))) + (δ : ℂ)‖
          ≤ ‖-(w - (ρ.val - (1 / 2 : ℂ)))‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
        _ = ‖w - (ρ.val - (1 / 2 : ℂ))‖ + ‖(δ : ℂ)‖ := by rw [norm_neg]
    have hδ_norm : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    rw [hδ_norm] at htri
    linarith
  have hf_sum : Summable f_term := by
    let C_w : ℝ := max (2 / d_sep) δ⁻¹
    refine Summable.of_norm_bounded ((summable_norm_weilSpectralCoeff pw0).mul_left C_w) fun ρ => ?_
    dsimp only [f_term]
    rw [norm_div]
    by_cases hρ : ρ = ρ_max
    · rw [hρ]
      have hsub : w - (ρ_max.val - (1 / 2 : ℂ)) = (δ : ℂ) := by dsimp only [w, w_max]; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · have hle := hden_ge ρ hρ
      calc ‖weilSpectralCoeff pw0 ρ‖ / ‖w - (ρ.val - (1 / 2 : ℂ))‖
          ≤ ‖weilSpectralCoeff pw0 ρ‖ / (d_sep / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hd_pos) hle
        _ = (2 / d_sep) * ‖weilSpectralCoeff pw0 ρ‖ := by ring
        _ ≤ C_w * ‖weilSpectralCoeff pw0 ρ‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  let rem_term : CriticalStripZero → ℂ := fun ρ => if ρ = ρ_max then 0 else f_term ρ
  have hsplit : weilSpectralResolvent pw0 w =
      weilSpectralCoeff pw0 ρ_max / (δ : ℂ) + ∑' ρ : CriticalStripZero, rem_term ρ := by
    have h1 := hf_sum.tsum_eq_add_tsum_ite ρ_max
    have hsub : w - (ρ_max.val - (1 / 2 : ℂ)) = (δ : ℂ) := by dsimp only [w, w_max]; ring
    change ∑' ρ, f_term ρ = _
    rw [h1]
    dsimp only [f_term, rem_term]
    rw [hsub]
  have hrem_bound : ‖∑' ρ : CriticalStripZero, rem_term ρ‖ ≤ M_rem := by
    have hrem_norm_le : ∀ ρ : CriticalStripZero, ‖rem_term ρ‖ ≤ (2 / d_sep) * ‖weilSpectralCoeff pw0 ρ‖ := by
      intro ρ
      dsimp only [rem_term, f_term]
      split_ifs with hρ
      · rw [norm_zero]; positivity
      · rw [norm_div]
        have hle := hden_ge ρ hρ
        calc ‖weilSpectralCoeff pw0 ρ‖ / ‖w - (ρ.val - (1 / 2 : ℂ))‖
            ≤ ‖weilSpectralCoeff pw0 ρ‖ / (d_sep / 2) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hd_pos) hle
          _ = (2 / d_sep) * ‖weilSpectralCoeff pw0 ρ‖ := by ring
    have hrem_norm_sum : Summable (fun ρ : CriticalStripZero => ‖rem_term ρ‖) :=
      ((summable_norm_weilSpectralCoeff pw0).mul_left (2 / d_sep)).of_nonneg_of_le
        (fun _ => norm_nonneg _) hrem_norm_le
    calc ‖∑' ρ : CriticalStripZero, rem_term ρ‖
        ≤ ∑' ρ : CriticalStripZero, ‖rem_term ρ‖ := norm_tsum_le_tsum_norm hrem_norm_sum
      _ ≤ ∑' ρ : CriticalStripZero, (2 / d_sep) * ‖weilSpectralCoeff pw0 ρ‖ :=
          hrem_norm_sum.tsum_le_tsum hrem_norm_le ((summable_norm_weilSpectralCoeff pw0).mul_left _)
      _ = M_rem := by rw [tsum_mul_left]
  -- 3. Multiply `weilCorrLaplace pw0 w = weilSpectralResolvent pw0 w` by `δ` and derive contradiction!
  have heq_w : weilCorrLaplace pw0 w =
      weilSpectralCoeff pw0 ρ_max / (δ : ℂ) + ∑' ρ : CriticalStripZero, rem_term ρ :=
    (heq_on_U w hw_mem).trans hsplit
  have hcoeff_eq : weilSpectralCoeff pw0 ρ_max =
      (δ : ℂ) * weilCorrLaplace pw0 w - (δ : ℂ) * (∑' ρ : CriticalStripZero, rem_term ρ) := by
    have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hmul := congrArg (fun z : ℂ => (δ : ℂ) * z) heq_w
    rw [mul_add, mul_div_cancel₀ _ hδ_ne] at hmul
    linear_combination -hmul
  have hcontra : ‖weilSpectralCoeff pw0 ρ_max‖ ≤ δ * (M₀ / w_max.re + M_rem) := by
    rw [hcoeff_eq]
    have hδ_norm : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc ‖(δ : ℂ) * weilCorrLaplace pw0 w - (δ : ℂ) * (∑' ρ : CriticalStripZero, rem_term ρ)‖
        ≤ ‖(δ : ℂ) * weilCorrLaplace pw0 w‖ + ‖(δ : ℂ) * (∑' ρ : CriticalStripZero, rem_term ρ)‖ :=
          norm_sub_le _ _
      _ = δ * ‖weilCorrLaplace pw0 w‖ + δ * ‖∑' ρ : CriticalStripZero, rem_term ρ‖ := by
          rw [norm_mul, norm_mul, hδ_norm]
      _ ≤ δ * (M₀ / w_max.re) + δ * M_rem := by gcongr
      _ = δ * (M₀ / w_max.re + M_rem) := by ring
  have hlt_half : δ * (M₀ / w_max.re + M_rem) < ‖weilSpectralCoeff pw0 ρ_max‖ / 2 := by
    have h1 : δ * (M₀ / w_max.re + M_rem) < δ * B_tot :=
      mul_lt_mul_of_pos_left (by dsimp only [B_tot]; linarith) hδ_pos
    have h2 : δ * B_tot ≤ ‖weilSpectralCoeff pw0 ρ_max‖ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hδ_le_ratio hB_tot_pos.le
      have hcancel : ‖weilSpectralCoeff pw0 ρ_max‖ / (2 * B_tot) * B_tot =
          ‖weilSpectralCoeff pw0 ρ_max‖ / 2 := by field_simp [hB_tot_pos.ne']
      linarith
    linarith
  linarith

/-- **THE COMPLETE, 100% UNCONDITIONAL WEIL (1952) POSITIVITY CRITERION EQUIVALENCE IN LEAN 4:**
`_root_.RiemannHypothesis ↔ ExactPaleyWienerWeilPositivity`
Proved with ZERO extra hypotheses and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only! -/
theorem riemannHypothesis_iff_exactPaleyWienerWeilPositivity :
    _root_.RiemannHypothesis ↔ ExactPaleyWienerWeilPositivity :=
  ⟨exactPaleyWienerWeilPositivity_of_riemannHypothesis,
   riemannHypothesis_of_exactPaleyWienerWeilPositivity⟩

end GeometricSingularityLoop
