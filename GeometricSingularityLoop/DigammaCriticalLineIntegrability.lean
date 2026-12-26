module

public import GeometricSingularityLoop.ReducedAsymptoticGuinandWeilBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Unconditional Cubic-Decay Envelope for `(1 + |y|) * ‖f̂(y)‖` on `ℝ`:**
For every `PaleyWienerTestFunction`, there exists `K ≥ 0` such that
`(1 + |y|) * ‖f̂(y)‖ ≤ K * (1 + y²)⁻¹` for all `y : ℝ`. -/
theorem PaleyWienerTestFunction.exists_linear_weighted_transform_bound
    (pw : PaleyWienerTestFunction) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ,
      (1 + |y|) * ‖loopMellinFourierTransform pw.f (y : ℂ)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  have hcont : Continuous (fun y : ℝ => loopMellinFourierTransform pw.f (y : ℂ)) :=
    (differentiable_loopMellinFourierTransform pw).continuous.comp Complex.continuous_ofReal
  have hcompact : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨y₀, _, hy₀⟩ := hcompact.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
    hcont.norm.continuousOn
  let M₀ : ℝ := ‖loopMellinFourierTransform pw.f (y₀ : ℂ)‖
  let C₃ : ℝ := pw.stripDecayConst 0 3
  let K : ℝ := 4 * max M₀ C₃
  have hM₀_nn : 0 ≤ M₀ := norm_nonneg _
  have hC₃_nn : 0 ≤ C₃ := pw.stripDecayConst_nonneg 0 3
  have hmax_nn : 0 ≤ max M₀ C₃ := le_trans hM₀_nn (le_max_left _ _)
  refine ⟨K, by dsimp [K]; linarith, fun y => ?_⟩
  have hpos_den : 0 < 1 + y ^ 2 := by positivity
  by_cases hy : |y| ≤ 1
  · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
    have hle_M : ‖loopMellinFourierTransform pw.f (y : ℂ)‖ ≤ M₀ := hy₀ hy_mem
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy_mem.1, hy_mem.2]
    have h1y : 1 + |y| ≤ 2 := by linarith
    have hinv : (1 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
      have hden : 1 + y ^ 2 ≤ 2 := by linarith
      have := inv_anti₀ hpos_den hden
      linarith
    calc (1 + |y|) * ‖loopMellinFourierTransform pw.f (y : ℂ)‖
        ≤ 2 * M₀ := mul_le_mul h1y hle_M (norm_nonneg _) (by positivity)
      _ ≤ 2 * max M₀ C₃ := by gcongr; exact le_max_left _ _
      _ = (2 * max M₀ C₃) * 1 := (mul_one _).symm
      _ ≤ (2 * max M₀ C₃) * (2 * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by linarith)
      _ = K * (1 + y ^ 2)⁻¹ := by dsimp [K]; ring
  · have hy_gt : 1 < |y| := lt_of_not_ge hy
    have hy_pos : 0 < |y| := lt_trans zero_lt_one hy_gt
    have hs_re : |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).re - 1 / 2| ≤ 0 := by simp
    have hs_im : |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| = |y| := by simp
    have hdec := norm_loopMellinFourierTransform_horizontal_decay pw hy_pos hs_re hs_im 3
    have hspec : criticalStripToSpectral ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = (y : ℂ) := by
      apply Complex.ext
      · simp [criticalStripToSpectral_re]
      · simp [criticalStripToSpectral_im]
    rw [hspec] at hdec
    have h1y : 1 + |y| ≤ 2 * |y| := by linarith
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    have hy2_gt : 1 < y ^ 2 := by rw [← hsq]; nlinarith
    have hinv_le : |y|⁻¹ ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [inv_pow, hsq]
      have hden_y2 : 0 < y ^ 2 := by linarith
      rw [show (2 : ℝ) * (1 + y ^ 2)⁻¹ = 2 / (1 + y ^ 2) by ring,
          inv_eq_one_div, div_le_div_iff₀ hden_y2 hpos_den]
      linarith
    have hprod_eq : (2 * |y|) * (C₃ * |y|⁻¹ ^ 3) = 2 * C₃ * |y|⁻¹ ^ 2 := by
      have hne : |y| ≠ 0 := ne_of_gt hy_pos
      field_simp [hne]
    calc (1 + |y|) * ‖loopMellinFourierTransform pw.f (y : ℂ)‖
        ≤ (2 * |y|) * (C₃ * |y|⁻¹ ^ 3) :=
          mul_le_mul h1y hdec (norm_nonneg _) (by positivity)
      _ = 2 * C₃ * |y|⁻¹ ^ 2 := hprod_eq
      _ ≤ 2 * C₃ * (2 * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ ≤ 2 * max M₀ C₃ * (2 * (1 + y ^ 2)⁻¹) := by
          gcongr; exact le_max_right _ _
      _ = K * (1 + y ^ 2)⁻¹ := by dsimp [K]; ring

/-- **Unconditional `L¹(ℝ)` Integrability of `y ↦ (1 + |y|) * ‖f̂(y)‖`:** -/
theorem PaleyWienerTestFunction.integrable_linear_weighted_norm_transform_real
    (pw : PaleyWienerTestFunction) :
    Integrable (fun y : ℝ => (1 + |y|) * ‖loopMellinFourierTransform pw.f (y : ℂ)‖) volume := by
  obtain ⟨K, _, hK⟩ := pw.exists_linear_weighted_transform_bound
  have hcont : Continuous (fun y : ℝ => (1 + |y|) * ‖loopMellinFourierTransform pw.f (y : ℂ)‖) :=
    (continuous_const.add continuous_abs).mul
      (((differentiable_loopMellinFourierTransform pw).continuous.comp Complex.continuous_ofReal).norm)
  have hdom : Integrable (fun y : ℝ => K * (1 + y ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul K
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact hK y

/-- **Full-Line Critical-Line Archimedean Spectral Integral (`(2π)⁻¹ ∫_ℝ (-log π + Re ψ(1/4 + i y / 2)) f̂_ref(y) dy`):** -/
noncomputable def criticalLineArchimedeanFullIntegral (pw : PaleyWienerTestFunction) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ,
      ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
      loopMellinFourierTransform pw.reflect.f (y : ℂ)

/-- **Continuity of `y ↦ (digamma (1/4 + i y / 2)).re` on `ℝ`:** -/
theorem continuous_re_digamma_criticalLine :
    Continuous (fun y : ℝ => (digamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)).re) := by
  have harg : Continuous (fun y : ℝ => ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  have hdig : Continuous (fun y : ℝ => digamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hdig_eq :
        (fun y : ℝ => digamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) =
        fun y : ℝ => weierstrassDigamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) := by
      ext y
      exact digamma_eq_weierstrassDigamma (by simp)
    rw [hdig_eq]
    exact differentiableOn_weierstrassDigamma.continuousOn.comp_continuous harg (fun y => by simp)
  exact Complex.continuous_re.comp hdig

/-- **Unconditional `L¹(ℝ)` Integrability of the Critical-Line Archimedean Spectral Integrand:** -/
theorem integrable_criticalLineArchimedeanIntegrand (pw : PaleyWienerTestFunction) :
    Integrable
      (fun y : ℝ =>
        ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ))
      volume := by
  have hcont : Continuous
      (fun y : ℝ =>
        ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ)) := by
    have h1 : Continuous (fun y : ℝ =>
        (2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ)) := by
      have hfn :
          (fun y : ℝ => 2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re) =
          fun y : ℝ => -Real.log Real.pi +
            (digamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)).re :=
        funext gammaRLogDeriv_criticalLine_re_eq_digamma
      rw [hfn]
      exact continuous_const.add continuous_re_digamma_criticalLine
    exact (Complex.continuous_ofReal.comp h1).mul
      ((differentiable_loopMellinFourierTransform pw.reflect).continuous.comp Complex.continuous_ofReal)
  let C₀ : ℝ := |Real.log Real.pi| + |Real.eulerMascheroniConstant| + digammaLinearBoundConst (1 / 4)
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀]
    have h := digammaLinearBoundConst_nonneg (a := 1 / 4) (by norm_num)
    positivity
  have hdom : Integrable
      (fun y : ℝ => C₀ * ((1 + |y|) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖))
      volume :=
    pw.reflect.integrable_linear_weighted_norm_transform_real.const_mul C₀
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, gammaRLogDeriv_criticalLine_re_eq_digamma]
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I
  have hs_re : (1 / 4 : ℝ) ≤ s.re := by simp [s]
  have hdig := norm_digamma_le_of_re_ge (a := 1 / 4) (by norm_num) hs_re
  have hs_sub : ‖s - 1‖ ≤ 1 + |y| := by
    have heq : s - 1 = ((-3 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [s]; push_cast; ring
    rw [heq]
    calc ‖((-3 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((-3 / 4 : ℝ) : ℂ)‖ + ‖((y / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |-3 / 4| + |y / 2| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 3 / 4 + |y| / 2 := by
          rw [abs_div (-3 : ℝ) 4, abs_div y 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
      _ ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hre_le : |(digamma s).re| ≤ ‖digamma s‖ := Complex.abs_re_le_norm (digamma s)
  have hfac : |-Real.log Real.pi + (digamma s).re| ≤ C₀ * (1 + |y|) := by
    have htri : |-Real.log Real.pi + (digamma s).re| ≤ |Real.log Real.pi| + |(digamma s).re| := by
      calc |-Real.log Real.pi + (digamma s).re|
          ≤ |-Real.log Real.pi| + |(digamma s).re| := abs_add_le _ _
        _ = |Real.log Real.pi| + |(digamma s).re| := by rw [abs_neg]
    have hc_nn : 0 ≤ digammaLinearBoundConst (1 / 4) := digammaLinearBoundConst_nonneg (by norm_num)
    have h1y_ge : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
    have hpi_nn : 0 ≤ |Real.log Real.pi| := abs_nonneg _
    have hγ_nn : 0 ≤ |Real.eulerMascheroniConstant| := abs_nonneg _
    dsimp [C₀]
    nlinarith [mul_le_mul_of_nonneg_left hs_sub hc_nn]
  calc |-Real.log Real.pi + (digamma s).re| * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖
      ≤ (C₀ * (1 + |y|)) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ = C₀ * ((1 + |y|) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖) := by ring

/-- **Unconditional Full-Line Convergence of `criticalLineArchimedeanGammaIntegral T pw` as `T → +∞`:** -/
theorem tendsto_criticalLineArchimedeanGammaIntegral_fullLine
    (pw : PaleyWienerTestFunction) :
    Tendsto (fun T : ℝ => criticalLineArchimedeanGammaIntegral T pw)
      atTop (𝓝 (criticalLineArchimedeanFullIntegral pw)) := by
  have hint := integrable_criticalLineArchimedeanIntegrand pw
  have hpi_cancel :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    push_cast
    field_simp [h2pi, Complex.I_ne_zero]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  have hlim' := hlim.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹
  refine hlim'.congr fun T => ?_
  unfold criticalLineArchimedeanGammaIntegral
  rw [← mul_assoc, hpi_cancel]
  rfl

/-- **Exact Real-Part Lorentzian Formula for Each Weierstrass Digamma Term on `s = 1/4 + i y / 2`:**
`Re(1/(k + 1) - 1/(k + 1/4 + i y / 2)) = 1/(k + 1) - 2*(2k + 1/2) / ((2k + 1/2)² + y²)`. -/
theorem re_weierstrassDigammaTerm_criticalLine (y : ℝ) (k : ℕ) :
    (weierstrassDigammaTerm (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) k).re =
      1 / ((k : ℝ) + 1) -
        2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) := by
  unfold weierstrassDigammaTerm
  rw [Complex.sub_re]
  have h1 : ((((k : ℂ) + 1)⁻¹)).re = 1 / ((k : ℝ) + 1) := by
    have hk : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hk, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have h2 :
      (((((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I + (k : ℂ))⁻¹)).re =
        2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) := by
    set w : ℂ := ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I + (k : ℂ)
    have hw_re : w.re = (k : ℝ) + 1 / 4 := by dsimp [w]; simp; ring
    have hw_im : w.im = y / 2 := by dsimp [w]; simp
    rw [Complex.inv_re, Complex.normSq_apply, hw_re, hw_im]
    have hden1 : 0 < ((k : ℝ) + 1 / 4) * ((k : ℝ) + 1 / 4) + (y / 2) * (y / 2) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hy_sq : 0 ≤ (y / 2) * (y / 2) := mul_self_nonneg (y / 2)
      nlinarith
    have hden2 : 0 < (2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hy_sq : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    rw [div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)]
    ring
  rw [h1, h2]

/-- **Exact Real-Part Weierstrass Lorentzian Series for `Re(digamma (1/4 + i y / 2))`:** -/
theorem re_digamma_criticalLine_eq_tsum (y : ℝ) :
    (digamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∑' k : ℕ,
          (1 / ((k : ℝ) + 1) -
            2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2)) := by
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s]
  rw [digamma_eq_weierstrassDigamma hs]
  unfold weierstrassDigamma
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  congr 1
  have hhas : HasSum (weierstrassDigammaTerm s) (∑' k : ℕ, weierstrassDigammaTerm s k) :=
    (summable_weierstrassDigammaTerm hs).hasSum
  have hre_has :
      HasSum (fun k : ℕ => (weierstrassDigammaTerm s k).re)
        (∑' k : ℕ, weierstrassDigammaTerm s k).re :=
    Complex.reCLM.hasSum hhas
  rw [← hre_has.tsum_eq]
  congr 1
  ext k
  exact re_weierstrassDigammaTerm_criticalLine y k

/-- **Term-by-Term Weierstrass–Fourier Interchange for `criticalLineArchimedeanFullIntegral pw`:**
Proves unconditionally via `MeasureTheory.hasSum_integral_of_summable_integral_norm` that
`criticalLineArchimedeanFullIntegral pw` equals
`-(log π + γ) * f(0) + ∑' k, (2π)⁻¹ ∫_ℝ (1/(k+1) - 2(2k+1/2)/((2k+1/2)² + y²)) f̂_ref(y) dy`. -/
theorem criticalLineArchimedeanFullIntegral_eq_tsum
    (pw : PaleyWienerTestFunction) :
    criticalLineArchimedeanFullIntegral pw =
      -(pw.f 0) * ((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∑' k : ℕ,
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ,
              ((1 / ((k : ℝ) + 1) -
                2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) *
              loopMellinFourierTransform pw.reflect.f (y : ℂ) := by
  let L : ℕ → ℝ → ℂ := fun k y =>
    ((1 / ((k : ℝ) + 1) -
      2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) *
    loopMellinFourierTransform pw.reflect.f (y : ℂ)
  have hterm_norm : ∀ (k : ℕ) (y : ℝ),
      ‖L k y‖ ≤ (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) *
        ((1 + |y|) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖) := by
    intro k y
    dsimp only [L]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← re_weierstrassDigammaTerm_criticalLine y k]
    set s : ℂ := ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I
    have hre_le := Complex.abs_re_le_norm (weierstrassDigammaTerm s k)
    have hwt := norm_weierstrassDigammaTerm_le (a := 1 / 4) (by norm_num) (s := s) (by simp [s]) k
    have hs_sub : ‖s - 1‖ ≤ 1 + |y| := by
      have heq : s - 1 = ((-3 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [s]; push_cast; ring
      rw [heq]
      calc ‖((-3 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((-3 / 4 : ℝ) : ℂ)‖ + ‖((y / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |-3 / 4| + |y / 2| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
        _ = 3 / 4 + |y| / 2 := by
            rw [abs_div (-3 : ℝ) 4, abs_div y 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num
        _ ≤ 1 + |y| := by linarith [abs_nonneg y]
    have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 / 4) := by positivity
    have h1 : |(weierstrassDigammaTerm s k).re| ≤
        (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) * (1 + |y|) := by
      calc |(weierstrassDigammaTerm s k).re|
          ≤ ‖weierstrassDigammaTerm s k‖ := hre_le
        _ ≤ ‖s - 1‖ / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4)) := hwt
        _ ≤ (1 + |y|) / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4)) :=
            div_le_div_of_nonneg_right hs_sub hden_pos.le
        _ = (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) * (1 + |y|) := by ring
    calc |(weierstrassDigammaTerm s k).re| * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖
        ≤ ((1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) * (1 + |y|)) *
            ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) *
            ((1 + |y|) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖) := by ring
  have hL_int : ∀ k : ℕ, Integrable (L k) volume := fun k => by
    have hcont : Continuous (L k) := by
      dsimp only [L]
      have hden_ne : ∀ y : ℝ, (2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2 ≠ 0 := fun y => by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        positivity
      have hreal : Continuous (fun y : ℝ =>
          1 / ((k : ℝ) + 1) - 2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2)) :=
        continuous_const.sub (continuous_const.div (continuous_const.add (continuous_pow 2)) hden_ne)
      exact (Complex.continuous_ofReal.comp hreal).mul
        ((differentiable_loopMellinFourierTransform pw.reflect).continuous.comp Complex.continuous_ofReal)
    exact Integrable.mono'
      (pw.reflect.integrable_linear_weighted_norm_transform_real.const_mul
        (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))))
      hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (hterm_norm k))
  let W_int : ℝ := ∫ y : ℝ, (1 + |y|) * ‖loopMellinFourierTransform pw.reflect.f (y : ℂ)‖
  have hW_nn : 0 ≤ W_int :=
    MeasureTheory.integral_nonneg fun y => mul_nonneg (by positivity) (norm_nonneg _)
  have hsum_norm : Summable (fun k : ℕ => ∫ y : ℝ, ‖L k y‖) := by
    have hdom : Summable (fun k : ℕ => (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) * W_int) :=
      (summable_inv_mul_add_pos (a := 1 / 4) (by norm_num)).mul_right W_int
    refine hdom.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg fun y => norm_nonneg _)
      (fun k => ?_)
    have hle := MeasureTheory.integral_mono (hL_int k).norm
      (pw.reflect.integrable_linear_weighted_norm_transform_real.const_mul
        (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))))
      (hterm_norm k)
    simpa [W_int, MeasureTheory.integral_const_mul] using hle
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hL_int hsum_norm
  have hswap_tsum :
      (∑' k : ℕ, ∫ y : ℝ, L k y) = ∫ y : ℝ, ∑' k : ℕ, L k y := hswap.tsum_eq
  -- Split the full critical-line integrand into constant `-(log π + γ)` plus `∑' k, L k y`
  have hconst_int :
      Integrable
        (fun y : ℝ =>
          (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ))
        volume :=
    pw.reflect.integrable_transform_real.const_mul _
  have hseries_eq :
      ∀ y : ℝ,
        ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) =
        (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) +
        ∑' k : ℕ, L k y := by
    intro y
    rw [gammaRLogDeriv_criticalLine_re_eq_digamma, re_digamma_criticalLine_eq_tsum]
    set s : ℂ := ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I
    have hs : 0 < s.re := by simp [s]
    have hsum_re :
        Summable (fun k : ℕ =>
          1 / ((k : ℝ) + 1) -
            2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2)) := by
      have hhas := Complex.reCLM.hasSum (summable_weierstrassDigammaTerm hs).hasSum
      exact (hhas.congr_fun fun k => (re_weierstrassDigammaTerm_criticalLine y k).symm).summable
    have hofReal_tsum :
        ((∑' k : ℕ,
            (1 / ((k : ℝ) + 1) -
              2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2)) : ℝ) : ℂ) =
          ∑' k : ℕ,
            ((1 / ((k : ℝ) + 1) -
              2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum_re.hasSum).tsum_eq.symm
    have hmul_tsum :
        (∑' k : ℕ,
            ((1 / ((k : ℝ) + 1) -
              2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) =
        ∑' k : ℕ, L k y := by
      simpa only [L] using (tsum_mul_right (a := loopMellinFourierTransform pw.reflect.f (y : ℂ))).symm
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_add, hofReal_tsum]
    calc (-(Real.log Real.pi : ℂ) + (-(Real.eulerMascheroniConstant : ℂ) +
            ∑' k : ℕ,
              ((1 / ((k : ℝ) + 1) -
                2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ))) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ)
        = (-((Real.log Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) +
          (∑' k : ℕ,
              ((1 / ((k : ℝ) + 1) -
                2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) := by ring
      _ = (-((Real.log Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ))) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) + ∑' k : ℕ, L k y := by
          rw [hmul_tsum]
  have hsum_int : Integrable (fun y : ℝ => ∑' k : ℕ, L k y) volume := by
    have heq_sub :
        (fun y : ℝ => ∑' k : ℕ, L k y) =
        fun y : ℝ =>
          ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) -
          (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) := by
      ext y; rw [hseries_eq y]; ring
    rw [heq_sub]
    exact (integrable_criticalLineArchimedeanIntegrand pw).sub hconst_int
  unfold criticalLineArchimedeanFullIntegral
  have hsplit :
      (∫ y : ℝ,
        ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
      (∫ y : ℝ,
        (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ)) +
      (∫ y : ℝ, ∑' k : ℕ, L k y) := by
    have hfun :
        (fun y : ℝ =>
          ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
        fun y : ℝ =>
          (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) +
          ∑' k : ℕ, L k y := funext hseries_eq
    rw [hfun]
    exact MeasureTheory.integral_add hconst_int hsum_int
  rw [hsplit, mul_add, ← hswap_tsum]
  -- Evaluate the constant term via Fourier inversion at `u = 0`
  have hconst_eval :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y : ℝ,
          (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
      -(pw.f 0) * ((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_const_mul]
    have hinv0 := pw.reflect.fourier_inversion_unconditional 0
    have hinv0' :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ) = pw.f 0 := by
      simpa [PaleyWienerTestFunction.reflect] using hinv0
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (-((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) *
            ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ))
        = -(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ)) *
          ((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) := by ring
      _ = -(pw.f 0) * ((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
          rw [hinv0']
  rw [hconst_eval, ← tsum_mul_left]

end GeometricSingularityLoop
