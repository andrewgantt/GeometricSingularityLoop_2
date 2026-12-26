module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import GeometricSingularityLoop.ZetaLogDerivHorizontalPigeonhole

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped ContDiff FourierTransform RealInnerProductSpace

/-- **Exponentially Tilted Paley–Wiener Test Function (`u ↦ f(u) * exp(σ₀ * u)`):**
Preserves smoothness and exact compact support radius `pw.A`. -/
noncomputable def PaleyWienerTestFunction.expTilt
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) : PaleyWienerTestFunction where
  f := fun u => pw.f u * Complex.exp ((σ₀ : ℂ) * (u : ℂ))
  A := pw.A
  hA := pw.hA
  smooth := by
    have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp ((σ₀ : ℂ) * (u : ℂ))) :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact pw.smooth.mul hexp
  support_subset := fun u hu => by rw [pw.support_subset u hu, zero_mul]

/-- **Vertical Line Shift Identity (`f̂((1/2 + σ₀ + i y - 1/2)/i) = (f_{σ₀})^(y)`):**
Evaluates the Paley–Wiener transform along the right vertical line `Re(s) = 1/2 + σ₀`
as the real-axis Fourier transform of the exponentially tilted function `pw.expTilt σ₀`. -/
theorem loopMellinFourierTransform_rightVertical_eq_expTilt
    (pw : PaleyWienerTestFunction) (σ₀ y : ℝ) :
    loopMellinFourierTransform pw.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ) := by
  have hspec :
      criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (y : ℂ) - (σ₀ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [criticalStripToSpectral_re]
    · simp [criticalStripToSpectral_im]
  rw [hspec]
  unfold loopMellinFourierTransform PaleyWienerTestFunction.expTilt
  dsimp only
  congr 1
  ext u
  rw [mul_assoc (pw.f u), ← Complex.exp_add]
  congr 2
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.I * ((y : ℂ) - (σ₀ : ℂ) * Complex.I) * (u : ℂ)
      = Complex.I * (y : ℂ) * (u : ℂ) - (Complex.I * Complex.I) * ((σ₀ : ℂ) * (u : ℂ)) := by ring
    _ = (σ₀ : ℂ) * (u : ℂ) + Complex.I * (y : ℂ) * (u : ℂ) := by rw [hI2]; ring

/-- **Unconditional `L¹(ℝ)` Integrability of `y ↦ f̂(y)` for Every `PaleyWienerTestFunction`:** -/
theorem PaleyWienerTestFunction.integrable_transform_real
    (pw : PaleyWienerTestFunction) :
    Integrable (fun y : ℝ => loopMellinFourierTransform pw.f (y : ℂ)) volume := by
  have hcont : Continuous (fun y : ℝ => loopMellinFourierTransform pw.f (y : ℂ)) :=
    (differentiable_loopMellinFourierTransform pw).continuous.comp Complex.continuous_ofReal
  have hcompact : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨y₀, _, hy₀⟩ := hcompact.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
    hcont.norm.continuousOn
  let M₀ : ℝ := ‖loopMellinFourierTransform pw.f (y₀ : ℂ)‖
  let C₂ : ℝ := pw.stripDecayConst 0 2
  let K : ℝ := 2 * max M₀ C₂
  have hdom : Integrable (fun y : ℝ => K * (1 + y ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul K
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hpos_den : 0 < 1 + y ^ 2 := by positivity
  by_cases hy : |y| ≤ 1
  · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
    have hle_M : ‖loopMellinFourierTransform pw.f (y : ℂ)‖ ≤ M₀ := hy₀ hy_mem
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy_mem.1, hy_mem.2]
    have hM_nn : 0 ≤ M₀ := norm_nonneg _
    have hM_le : M₀ ≤ max M₀ C₂ := le_max_left _ _
    calc ‖loopMellinFourierTransform pw.f (y : ℂ)‖
        ≤ M₀ := hle_M
      _ ≤ max M₀ C₂ := hM_le
      _ = max M₀ C₂ * 1 := (mul_one _).symm
      _ ≤ max M₀ C₂ * (2 * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (by
            have : (1 + y ^ 2) ≤ 2 := by linarith
            have := inv_anti₀ hpos_den this
            linarith) (le_trans hM_nn hM_le)
      _ = K * (1 + y ^ 2)⁻¹ := by dsimp [K]; ring
  · have hy_gt : 1 < |y| := lt_of_not_ge hy
    have hy_pos : 0 < |y| := lt_trans zero_lt_one hy_gt
    have hs_re : |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).re - 1 / 2| ≤ 0 := by simp
    have hs_im : |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| = |y| := by simp
    have hdec := norm_loopMellinFourierTransform_horizontal_decay pw hy_pos hs_re hs_im 2
    have hspec : criticalStripToSpectral ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = (y : ℂ) := by
      apply Complex.ext
      · simp [criticalStripToSpectral_re]
      · simp [criticalStripToSpectral_im]
    rw [hspec] at hdec
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    have hy2_gt : 1 < y ^ 2 := by
      rw [← hsq]; nlinarith
    have hinv_le : |y|⁻¹ ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [inv_pow, hsq]
      have hden_y2 : 0 < y ^ 2 := by linarith
      rw [show (2 : ℝ) * (1 + y ^ 2)⁻¹ = 2 / (1 + y ^ 2) by ring,
          inv_eq_one_div, div_le_div_iff₀ hden_y2 hpos_den]
      linarith
    have hC₂_nn : 0 ≤ C₂ := by
      have : 0 ≤ C₂ * |y|⁻¹ ^ 2 := le_trans (norm_nonneg _) hdec
      exact nonneg_of_mul_nonneg_left this (by positivity)
    calc ‖loopMellinFourierTransform pw.f (y : ℂ)‖
        ≤ C₂ * |y|⁻¹ ^ 2 := hdec
      _ ≤ C₂ * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le hC₂_nn
      _ ≤ max M₀ C₂ * (2 * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = K * (1 + y ^ 2)⁻¹ := by dsimp [K]; ring

/-- **Exact Bridge Between Mathlib's `𝓕 pw.f` and `loopMellinFourierTransform pw.f`:** -/
theorem PaleyWienerTestFunction.fourier_eq_loopMellinFourierTransform
    (pw : PaleyWienerTestFunction) (ξ : ℝ) :
    𝓕 pw.f ξ = loopMellinFourierTransform pw.f (((-2 * Real.pi * ξ : ℝ) : ℂ)) := by
  rw [Real.fourier_eq']
  unfold loopMellinFourierTransform
  congr 1
  ext u
  rw [smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **Unconditional Fourier Inversion for Every `PaleyWienerTestFunction`:**
`(2π)⁻¹ ∫ y : ℝ, f̂(y) * exp(-I * y * u) dy = f(u)`. -/
theorem PaleyWienerTestFunction.fourier_inversion_unconditional
    (pw : PaleyWienerTestFunction) (u : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, loopMellinFourierTransform pw.f (y : ℂ) *
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) =
      pw.f u := by
  have hf_int : Integrable pw.f volume :=
    pw.smooth.continuous.integrable_of_hasCompactSupport pw.hasCompactSupport
  have hF_int : Integrable (𝓕 pw.f) volume := by
    have heq : 𝓕 pw.f = fun ξ : ℝ =>
        loopMellinFourierTransform pw.f (((-2 * Real.pi * ξ : ℝ) : ℂ)) := by
      ext ξ; exact pw.fourier_eq_loopMellinFourierTransform ξ
    rw [heq]
    have hc : (-2 * Real.pi : ℝ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) Real.pi_pos.ne'
    exact pw.integrable_transform_real.comp_mul_left' hc
  have hinv := pw.smooth.continuous.fourierInv_fourier_eq hf_int hF_int
  have hu := congr_fun hinv u
  rw [Real.fourierInv_eq'] at hu
  rw [← hu]
  have hfun :
      (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ⟪ξ, u⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 pw.f ξ) =
      fun ξ : ℝ =>
        (fun y : ℝ => loopMellinFourierTransform pw.f (y : ℂ) *
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) ((-2 * Real.pi) * ξ) := by
    ext ξ
    rw [pw.fourier_eq_loopMellinFourierTransform ξ, smul_eq_mul, mul_comm]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hfun]
  have hcomp := Measure.integral_comp_mul_left
    (g := fun y : ℝ => loopMellinFourierTransform pw.f (y : ℂ) *
      Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))
    (-2 * Real.pi)
  rw [hcomp, abs_inv, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  simp [Complex.real_smul]

/-- **Exact Term-by-Term Right-Vertical Dirichlet Integral via Fourier Inversion:**
For every `pw : PaleyWienerTestFunction`, `σ₀ : ℝ`, and `n ≠ 0`:
`(2π)⁻¹ ∫ y : ℝ, (Λ(n) / n^{1/2 + σ₀ + i y}) * f̂((1/2 + σ₀ + i y - 1/2)/i) dy = (Λ(n) / √n) * f(log n)`. -/
theorem rightVertical_dirichlet_term_fourier_inversion
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ,
          LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
            (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) n *
          loopMellinFourierTransform pw.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        pw.f (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hcpow : ∀ y : ℝ,
      ((n : ℂ) ^ (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))⁻¹ =
        (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (y : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ)) := by
    intro y
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnc_ne,
        hlog,
        Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint_eq :
      (fun y : ℝ =>
        LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) n *
        loopMellinFourierTransform pw.f
          (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ =>
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ)) *
          (loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ) *
            Complex.exp (-Complex.I * (y : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) := by
    ext y
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, hcpow y,
        loopMellinFourierTransform_rightVertical_eq_expTilt]
    ring
  rw [hint_eq, MeasureTheory.integral_const_mul,
      show ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ)) *
            ∫ y : ℝ, loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ) *
              Complex.exp (-Complex.I * (y : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) =
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ) *
              Complex.exp (-Complex.I * (y : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) by ring,
      (pw.expTilt σ₀).fourier_inversion_unconditional (Real.log (n : ℝ))]
  unfold PaleyWienerTestFunction.expTilt
  dsimp only
  have hexp_cancel :
      (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ) *
        Complex.exp ((σ₀ : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ)) =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  calc (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ)) *
        (pw.f (Real.log (n : ℝ)) * Complex.exp ((σ₀ : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ)))
      = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((((n : ℝ) ^ (-(1 / 2 + σ₀)) : ℝ) : ℂ) *
            Complex.exp ((σ₀ : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) *
          pw.f (Real.log (n : ℝ)) := by ring
    _ = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          pw.f (Real.log (n : ℝ)) := by rw [hexp_cancel]
    _ = ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          pw.f (Real.log (n : ℝ)) := by
        rw [div_eq_mul_inv, Complex.ofReal_mul]

/-- **Unconditional Full-Line Right-Vertical Contour Evaluation (`Re(s) = 1/2 + σ₀ > 1`):**
Evaluates the infinite right vertical line integral of `weilZetaContourIntegrand pw`
unconditionally via dominated convergence (`hasSum_integral_of_summable_integral_norm`)
and Fourier inversion (`rightVertical_dirichlet_term_fourier_inversion`), recovering
the exact positive-frequency von Mangoldt prime-orbit series `-∑' n, (Λ(n) / √n) f(log n)`. -/
theorem rightVertical_fullLine_integral_eq_neg_primeOrbit_half
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      -∑' n : ℕ,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          pw.f (Real.log (n : ℝ)) := by
  have hgt1 : 1 < 1 / 2 + σ₀ := by linarith
  have hpi_cancel :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    push_cast
    field_simp [h2pi, Complex.I_ne_zero]
  rw [← mul_assoc, hpi_cancel]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
      (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) n *
    loopMellinFourierTransform pw.f
      (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  have hint_tilt : Integrable (fun y : ℝ => loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ)) volume :=
    (pw.expTilt σ₀).integrable_transform_real
  have hF_norm : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ =
        (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + σ₀)) *
          ‖loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ)‖ := by
    intro n y
    dsimp only [F]
    rw [norm_mul, norm_LSeries_term_vonMangoldt,
        loopMellinFourierTransform_rightVertical_eq_expTilt]
    simp
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    dsimp only [F]
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul ?_ ((differentiable_loopMellinFourierTransform_spectral pw).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    by_cases hn : n = 0
    · subst hn; simp only [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      refine continuous_const.div ?_ (fun y => ?_)
      · refine Continuous.cpow continuous_const
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) ?_
        intro _; left; exact_mod_cast Nat.pos_of_ne_zero hn
      · rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨hn0, _⟩; exact hn (Nat.cast_eq_zero.mp hn0)
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    refine Integrable.mono'
      (hint_tilt.norm.const_mul
        (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + σ₀)))
      (hF_meas n) (Filter.Eventually.of_forall fun y => by rw [hF_norm n y])
  have hF_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖F n y‖) := by
    have heq : (fun n : ℕ => ∫ y : ℝ, ‖F n y‖) =
        fun n : ℕ =>
          (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + σ₀)) *
            ∫ y : ℝ, ‖loopMellinFourierTransform (pw.expTilt σ₀).f (y : ℂ)‖ := by
      ext n
      simp_rw [hF_norm n]
      exact MeasureTheory.integral_const_mul _ _
    rw [heq]
    exact (summable_vonMangoldt_majorant hgt1).mul_right _
  have hintegrand_eq :
      (fun y : ℝ =>
        weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => -(∑' n : ℕ, F n y) := by
    ext y
    unfold weilZetaContourIntegrand
    have hre : 1 < (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hgt1
    rw [zetaLogDeriv_eq_neg_tsum_vonMangoldt hre, neg_mul]
    congr 1
    rw [← tsum_mul_right]
  rw [hintegrand_eq, MeasureTheory.integral_neg, mul_neg,
      (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm,
      ← tsum_mul_left]
  congr 1
  congr 1
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [F, LSeries.term_zero]
  · rw [ite_eq_right hn]
    exact rightVertical_dirichlet_term_fourier_inversion pw σ₀ hn

/-- **Asymptotic Truncated Right-Vertical Convergence (`T → +∞`) to the Prime-Orbit Half-Trace:** -/
theorem tendsto_rightVertical_integral_neg_primeOrbit_half
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Tendsto
      (fun T : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (-∑' n : ℕ,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          pw.f (Real.log (n : ℝ)))) := by
  have hgt1 : 1 < 1 / 2 + σ₀ := by linarith
  have hint :
      Integrable (fun y : ℝ =>
        weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun y : ℝ =>
        weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold weilZetaContourIntegrand
      refine Continuous.mul ?_ ((differentiable_loopMellinFourierTransform_spectral pw).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      have hdiff_on : DifferentiableOn ℂ zetaLogDeriv {s : ℂ | 1 < s.re} := by
        intro s hs
        have hs1 : s ≠ 1 := by intro h1; rw [h1] at hs; simp at hs
        have hnz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
        exact (differentiableAt_zetaLogDeriv hs1 hnz).differentiableWithinAt
      exact hdiff_on.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun y => by simpa using hgt1)
    have hdom := (pw.expTilt σ₀).integrable_transform_real.norm.const_mul
      (zetaLogDerivHalfPlaneConst (1 / 2 + σ₀))
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    unfold weilZetaContourIntegrand
    rw [norm_mul, loopMellinFourierTransform_rightVertical_eq_expTilt]
    exact mul_le_mul_of_nonneg_right
      (norm_zetaLogDeriv_le_of_re_ge hgt1 (by simp)) (norm_nonneg _)
  rw [← rightVertical_fullLine_integral_eq_neg_primeOrbit_half pw hσ₀]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  exact (htend.const_mul Complex.I).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹

end GeometricSingularityLoop
