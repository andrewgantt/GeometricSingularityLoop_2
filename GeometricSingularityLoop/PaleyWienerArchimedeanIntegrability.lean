module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import GeometricSingularityLoop.PaleyWienerPrimeOrbitFiniteness

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- Positivity of the hyperbolic archimedean kernel `1 / (2 * cosh (u / 2))`. -/
theorem archimedeanCoshKernel_pos (u : ℝ) :
    0 < archimedeanCoshKernel u := by
  unfold archimedeanCoshKernel
  have hcosh : 0 < Real.cosh (u / 2) := Real.cosh_pos (u / 2)
  positivity

/-- Evenness of the hyperbolic archimedean kernel. -/
theorem archimedeanCoshKernel_neg (u : ℝ) :
    archimedeanCoshKernel (-u) = archimedeanCoshKernel u := by
  unfold archimedeanCoshKernel
  rw [neg_div, Real.cosh_neg]

/-- Continuity of the hyperbolic archimedean kernel. -/
theorem continuous_archimedeanCoshKernel : Continuous archimedeanCoshKernel := by
  unfold archimedeanCoshKernel
  refine continuous_const.div (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))) ?_
  intro u
  have hcosh : 0 < Real.cosh (u / 2) := Real.cosh_pos (u / 2)
  positivity

/-- Exponential decay bound: `1 / (2 * cosh (u / 2)) ≤ exp (-|u| / 2)`. -/
theorem archimedeanCoshKernel_le_exp_neg_half (u : ℝ) :
    archimedeanCoshKernel u ≤ Real.exp (-|u| / 2) := by
  unfold archimedeanCoshKernel
  have hsum : Real.exp (|u| / 2) ≤ 2 * Real.cosh (u / 2) := by
    rw [Real.cosh_eq]
    have hmul : 2 * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) =
        Real.exp (u / 2) + Real.exp (-(u / 2)) := by ring
    rw [hmul]
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
      linarith [Real.exp_pos (-(u / 2))]
    · rw [abs_of_neg (lt_of_not_ge hu)]
      have hneg : -u / 2 = -(u / 2) := by ring
      rw [hneg]
      linarith [Real.exp_pos (u / 2)]
  have hexp_pos : 0 < Real.exp (|u| / 2) := Real.exp_pos _
  calc 1 / (2 * Real.cosh (u / 2))
      ≤ 1 / Real.exp (|u| / 2) := one_div_le_one_div_of_le hexp_pos hsum
    _ = (Real.exp (|u| / 2))⁻¹ := one_div _
    _ = Real.exp (-(|u| / 2)) := (Real.exp_neg _).symm
    _ = Real.exp (-|u| / 2) := by ring_nf

/-- Product decay bound: `exp (-|u| / 2) * archimedeanCoshKernel u ≤ exp (-|u|)`. -/
theorem exp_neg_half_mul_archimedeanCoshKernel_le (u : ℝ) :
    Real.exp (-|u| / 2) * archimedeanCoshKernel u ≤ Real.exp (-|u|) := by
  calc Real.exp (-|u| / 2) * archimedeanCoshKernel u
      ≤ Real.exp (-|u| / 2) * Real.exp (-|u| / 2) :=
        mul_le_mul_of_nonneg_left (archimedeanCoshKernel_le_exp_neg_half u) (Real.exp_pos _).le
    _ = Real.exp (-|u| / 2 + -|u| / 2) := (Real.exp_add _ _).symm
    _ = Real.exp (-|u|) := by ring_nf

/-- Global `L¹(ℝ)` integrability of `u ↦ exp (-|u|)`. -/
theorem integrable_exp_neg_abs : Integrable (fun u : ℝ => Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-1 * u)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro u hu
    dsimp only
    rw [abs_of_pos hu]
    ring_nf
  have hneg : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Iic 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (1 * u)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic (by norm_num) 0
    refine h1.congr_fun ?_ measurableSet_Iic
    intro u hu
    dsimp only
    rw [abs_of_nonpos hu]
    ring_nf
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

/-- Compactly supported part of the archimedean integrand is Lebesgue integrable. -/
theorem PaleyWienerTestFunction.integrable_archimedeanTestPart
    (pw : PaleyWienerTestFunction) :
    Integrable (fun u : ℝ => pw.f u * (archimedeanCoshKernel u : ℂ)) volume := by
  have hcont : Continuous (fun u : ℝ => pw.f u * (archimedeanCoshKernel u : ℂ)) :=
    pw.smooth.continuous.mul (Complex.continuous_ofReal.comp continuous_archimedeanCoshKernel)
  exact hcont.integrable_of_hasCompactSupport pw.hasCompactSupport.mul_right

/-- Subtracted exponential kernel part of the archimedean integrand is Lebesgue integrable. -/
theorem integrable_archimedeanSubPart (c : ℂ) :
    Integrable
      (fun u : ℝ =>
        c * Complex.exp (-((|u| / 2 : ℝ) : ℂ)) * (archimedeanCoshKernel u : ℂ))
      volume := by
  have hdom : Integrable (fun u : ℝ => ‖c‖ * Real.exp (-|u|)) volume :=
    integrable_exp_neg_abs.const_mul ‖c‖
  have hmeas :
      AEStronglyMeasurable
        (fun u : ℝ =>
          c * Complex.exp (-((|u| / 2 : ℝ) : ℂ)) * (archimedeanCoshKernel u : ℂ))
        volume := by
    have hc : Continuous (fun u : ℝ =>
        c * Complex.exp (-((|u| / 2 : ℝ) : ℂ)) * (archimedeanCoshKernel u : ℂ)) :=
      (continuous_const.mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_abs.div_const 2)).neg))).mul
        (Complex.continuous_ofReal.comp continuous_archimedeanCoshKernel)
    exact hc.aestronglyMeasurable
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (archimedeanCoshKernel_pos u).le]
  have hre : (-((|u| / 2 : ℝ) : ℂ)).re = -|u| / 2 := by
    simp [neg_div]
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_neg_half_mul_archimedeanCoshKernel_le u) (norm_nonneg c)

/-- **Unconditional `L¹(ℝ)` Integrability of the Archimedean Density Integrand:**
For every `pw : PaleyWienerTestFunction`, the integrand in `archimedeanDensityIntegral pw.f`
is unconditionally Lebesgue integrable on `ℝ`. -/
theorem PaleyWienerTestFunction.integrable_archimedeanIntegrand
    (pw : PaleyWienerTestFunction) :
    Integrable
      (fun u : ℝ =>
        (pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ))
      volume := by
  have hrewrite :
      (fun u : ℝ =>
        (pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) =
      fun u : ℝ =>
        pw.f u * (archimedeanCoshKernel u : ℂ) -
          pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ)) * (archimedeanCoshKernel u : ℂ) := by
    ext u; ring
  rw [hrewrite]
  exact pw.integrable_archimedeanTestPart.sub (integrable_archimedeanSubPart (pw.f 0))

/-- **General Complex Conjugation Identity (`(f̃)^(z) = conj (f̂(conj z))`):**
Extends `transform_involution_real` from the real axis to the entire complex plane `ℂ`. -/
theorem PaleyWienerTestFunction.transform_involution_conj
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (weilInvolution pw.f) z =
      starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)) := by
  unfold loopMellinFourierTransform weilInvolution
  have h_refl :
      (∫ u : ℝ, starRingEnd ℂ (pw.f (-u)) * Complex.exp (Complex.I * z * (u : ℂ))) =
      ∫ u : ℝ, starRingEnd ℂ (pw.f u) * Complex.exp (Complex.I * z * ((-u : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; ext u; simp
  rw [h_refl]
  have h_conj_integrand :
      (fun u : ℝ =>
        starRingEnd ℂ (pw.f u) * Complex.exp (Complex.I * z * ((-u : ℝ) : ℂ))) =
      fun u : ℝ =>
        Complex.conjCLE (pw.f u * Complex.exp (Complex.I * starRingEnd ℂ z * (u : ℂ))) := by
    ext u
    simp only [Complex.conjCLE_apply, map_mul]
    rw [← Complex.exp_conj]
    congr 2
    simp [mul_comm]
  rw [h_conj_integrand, Complex.conjCLE.integral_comp_comm (μ := volume)]
  rfl

/-- **Hermitian Symmetry of the Symmetric Pole Contribution:** -/
theorem weilPoleContribution_involution (pw : PaleyWienerTestFunction) :
    weilPoleContribution (weilInvolution pw.f) =
      starRingEnd ℂ (weilPoleContribution pw.f) := by
  unfold weilPoleContribution
  rw [pw.transform_involution_conj (Complex.I / 2),
      pw.transform_involution_conj (-Complex.I / 2), map_add]
  have h1 : starRingEnd ℂ (Complex.I / 2) = -Complex.I / 2 := by simp [map_ofNat]
  have h2 : starRingEnd ℂ (-Complex.I / 2) = Complex.I / 2 := by simp [map_ofNat]
  rw [h1, h2, add_comm]

/-- **Hermitian Symmetry of the Archimedean Density Integral:** -/
theorem archimedeanDensityIntegral_involution (pw : PaleyWienerTestFunction) :
    archimedeanDensityIntegral (weilInvolution pw.f) =
      starRingEnd ℂ (archimedeanDensityIntegral pw.f) := by
  unfold archimedeanDensityIntegral
  have hf0 : weilInvolution pw.f 0 = starRingEnd ℂ (pw.f 0) := by
    unfold weilInvolution; simp
  have h_refl :
      (∫ u : ℝ,
        (weilInvolution pw.f u - weilInvolution pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) =
      ∫ u : ℝ,
        (starRingEnd ℂ (pw.f u) - starRingEnd ℂ (pw.f 0) * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ) := by
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; ext u
    unfold weilInvolution
    rw [neg_neg, abs_neg, archimedeanCoshKernel_neg, neg_zero]
  rw [h_refl, hf0]
  have h_conj :
      (fun u : ℝ =>
        (starRingEnd ℂ (pw.f u) - starRingEnd ℂ (pw.f 0) * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) =
      fun u : ℝ =>
        Complex.conjCLE
          ((pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
            (archimedeanCoshKernel u : ℂ)) := by
    ext u
    simp only [Complex.conjCLE_apply, map_mul, map_sub, Complex.conj_ofReal]
    rw [← Complex.exp_conj]
    simp [map_ofNat]
  rw [h_conj, Complex.conjCLE.integral_comp_comm (μ := volume)]
  simp only [Complex.conjCLE_apply, map_sub, map_mul, map_neg, Complex.conj_ofReal]

/-- **Hermitian Symmetry of the Total Archimedean + Pole Trace:** -/
theorem explicitArchimedeanTrace_involution (pw : PaleyWienerTestFunction) :
    explicitArchimedeanTrace (weilInvolution pw.f) =
      starRingEnd ℂ (explicitArchimedeanTrace pw.f) := by
  unfold explicitArchimedeanTrace
  rw [weilPoleContribution_involution pw, archimedeanDensityIntegral_involution pw, map_add]

/-- **Unconditional Real-Valuedness of the Archimedean Trace on Self-Convolutions:** -/
theorem explicitArchimedeanTrace_selfConvolution_im_eq_zero
    (pw : PaleyWienerTestFunction) :
    (explicitArchimedeanTrace (weilSelfConvolution pw.f)).im = 0 := by
  have h := explicitArchimedeanTrace_involution pw.selfConvolveUnconditional
  change explicitArchimedeanTrace (weilInvolution (weilSelfConvolution pw.f)) =
    starRingEnd ℂ (explicitArchimedeanTrace (weilSelfConvolution pw.f)) at h
  rw [weilInvolution_weilSelfConvolution] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **Unconditional Real-Valuedness of the Full Explicit-Formula RHS on Self-Convolutions:**
For every `pw : PaleyWienerTestFunction`,
`explicitArchimedeanTrace (f * f̃) - explicitPrimeOrbitTrace (f * f̃)` is purely real. -/
theorem explicitFormulaRHS_selfConvolution_im_eq_zero
    (pw : PaleyWienerTestFunction) :
    (explicitArchimedeanTrace (weilSelfConvolution pw.f) -
      explicitPrimeOrbitTrace (weilSelfConvolution pw.f)).im = 0 := by
  rw [Complex.sub_im,
      explicitArchimedeanTrace_selfConvolution_im_eq_zero pw,
      explicitPrimeOrbitTrace_selfConvolution_im_eq_zero pw,
      sub_zero]

/-- **Real-Part Convergence Corollary for Self-Convolution Explicit Formula:** -/
theorem PaleyWienerContourSequence.tendsto_selfConvolution_re_explicit_formula
    (seq : PaleyWienerContourSequence) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros).re)
      atTop
      (𝓝 ((explicitArchimedeanTrace (weilSelfConvolution pw.f) -
            explicitPrimeOrbitTrace (weilSelfConvolution pw.f)).re)) ∧
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros).im)
      atTop
      (𝓝 0) := by
  have hlim := (seq.tendsto_selfConvolution_fully_unconditional pw).1
  refine ⟨Complex.continuous_re.continuousAt.tendsto.comp hlim, ?_⟩
  have him := Complex.continuous_im.continuousAt.tendsto.comp hlim
  rwa [explicitFormulaRHS_selfConvolution_im_eq_zero pw] at him

/-- **Linearity of `explicitArchimedeanTrace` Under Scalar Multiplication:** -/
theorem explicitArchimedeanTrace_smul (c : ℂ) (pw : PaleyWienerTestFunction) :
    explicitArchimedeanTrace (pw.smul c).f = c * explicitArchimedeanTrace pw.f := by
  unfold explicitArchimedeanTrace weilPoleContribution archimedeanDensityIntegral
  rw [loopMellinFourierTransform_smul c pw (Complex.I / 2),
      loopMellinFourierTransform_smul c pw (-Complex.I / 2)]
  change _ + (-(c * pw.f 0) * (Real.log Real.pi : ℂ) -
    ∫ u : ℝ, (c * pw.f u - c * pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
      (archimedeanCoshKernel u : ℂ)) = _
  have hpull :
      (fun u : ℝ =>
        (c * pw.f u - c * pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) =
      fun u : ℝ =>
        c * ((pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) := by
    ext u; ring
  rw [hpull, MeasureTheory.integral_const_mul]
  ring

/-- **Linearity of `explicitArchimedeanTrace` Under Addition:** -/
theorem explicitArchimedeanTrace_add (pw₁ pw₂ : PaleyWienerTestFunction) :
    explicitArchimedeanTrace (pw₁.add pw₂).f =
      explicitArchimedeanTrace pw₁.f + explicitArchimedeanTrace pw₂.f := by
  unfold explicitArchimedeanTrace weilPoleContribution archimedeanDensityIntegral
  rw [loopMellinFourierTransform_add pw₁ pw₂ (Complex.I / 2),
      loopMellinFourierTransform_add pw₁ pw₂ (-Complex.I / 2)]
  change _ + (-((pw₁.f 0 + pw₂.f 0)) * (Real.log Real.pi : ℂ) -
    ∫ u : ℝ, ((pw₁.f u + pw₂.f u) - (pw₁.f 0 + pw₂.f 0) * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
      (archimedeanCoshKernel u : ℂ)) = _
  have hsplit :
      (fun u : ℝ =>
        ((pw₁.f u + pw₂.f u) - (pw₁.f 0 + pw₂.f 0) * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)) =
      fun u : ℝ =>
        (pw₁.f u - pw₁.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ) +
        (pw₂.f u - pw₂.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ) := by
    ext u; ring
  rw [hsplit, MeasureTheory.integral_add
    pw₁.integrable_archimedeanIntegrand pw₂.integrable_archimedeanIntegrand]
  ring

end GeometricSingularityLoop
