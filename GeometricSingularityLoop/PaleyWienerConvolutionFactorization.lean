module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import GeometricSingularityLoop.PaleyWienerConvolutionClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff

/-- **Exponential Kernel Splitting (Negative Sign):**
`exp (-I * z * u) = exp (-I * z * v) * exp (-I * z * (u - v))`. -/
theorem exp_neg_I_kernel_split (z : ℂ) (u v : ℝ) :
    Complex.exp (-Complex.I * z * (u : ℂ)) =
      Complex.exp (-Complex.I * z * (v : ℂ)) *
        Complex.exp (-Complex.I * z * ((u - v : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Exponential Kernel Splitting (Positive Sign, Matching `loopMellinFourierTransform`):**
`exp (I * z * u) = exp (I * z * v) * exp (I * z * (u - v))`. -/
theorem exp_I_kernel_split (z : ℂ) (u v : ℝ) :
    Complex.exp (Complex.I * z * (u : ℂ)) =
      Complex.exp (Complex.I * z * (v : ℂ)) *
        Complex.exp (Complex.I * z * ((u - v : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every `PaleyWienerTestFunction` has compact support contained in `[-A, A]`. -/
theorem PaleyWienerTestFunction.hasCompactSupport (pw : PaleyWienerTestFunction) :
    HasCompactSupport pw.f := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -pw.A) (b := pw.A)) ?_
  intro u hu
  exact pw.eq_zero_of_not_mem_Icc hu

/-- The Fourier-weighted integrand `u ↦ pw.f u * exp (I * z * u)` is continuous. -/
theorem PaleyWienerTestFunction.continuous_fourierIntegrand
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    Continuous (fun u : ℝ => pw.f u * Complex.exp (Complex.I * z * (u : ℂ))) :=
  pw.smooth.continuous.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- The Fourier-weighted integrand `u ↦ pw.f u * exp (I * z * u)` is compactly supported. -/
theorem PaleyWienerTestFunction.hasCompactSupport_fourierIntegrand
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    HasCompactSupport (fun u : ℝ => pw.f u * Complex.exp (Complex.I * z * (u : ℂ))) :=
  pw.hasCompactSupport.mul_right

/-- The Fourier-weighted integrand `u ↦ pw.f u * exp (I * z * u)` is Lebesgue integrable on `ℝ`. -/
theorem PaleyWienerTestFunction.integrable_fourierIntegrand
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    Integrable (fun u : ℝ => pw.f u * Complex.exp (Complex.I * z * (u : ℂ))) volume :=
  (pw.continuous_fourierIntegrand z).integrable_of_hasCompactSupport
    (pw.hasCompactSupport_fourierIntegrand z)

/-- The shifted product kernel `(u, v) ↦ g₁(v) * g₂(u - v)` is integrable on `ℝ × ℝ`
for any two `PaleyWienerTestFunction`s `pw₁, pw₂` and any `z : ℂ`. -/
theorem PaleyWienerTestFunction.integrable_convolutionFourierKernel
    (pw₁ pw₂ : PaleyWienerTestFunction) (z : ℂ) :
    Integrable
      (fun p : ℝ × ℝ =>
        (pw₁.f p.2 * Complex.exp (Complex.I * z * (p.2 : ℂ))) *
          (pw₂.f (p.1 - p.2) * Complex.exp (Complex.I * z * ((p.1 - p.2 : ℝ) : ℂ))))
      (volume.prod volume) := by
  have hcont :
      Continuous
        (fun p : ℝ × ℝ =>
          (pw₁.f p.2 * Complex.exp (Complex.I * z * (p.2 : ℂ))) *
            (pw₂.f (p.1 - p.2) * Complex.exp (Complex.I * z * ((p.1 - p.2 : ℝ) : ℂ)))) :=
    ((pw₁.continuous_fourierIntegrand z).comp continuous_snd).mul
      ((pw₂.continuous_fourierIntegrand z).comp (continuous_fst.sub continuous_snd))
  have hcs :
      HasCompactSupport
        (fun p : ℝ × ℝ =>
          (pw₁.f p.2 * Complex.exp (Complex.I * z * (p.2 : ℂ))) *
            (pw₂.f (p.1 - p.2) * Complex.exp (Complex.I * z * ((p.1 - p.2 : ℝ) : ℂ)))) := by
    refine HasCompactSupport.intro
      ((isCompact_Icc (a := -(pw₁.A + pw₂.A)) (b := pw₁.A + pw₂.A)).prod
        (isCompact_Icc (a := -pw₁.A) (b := pw₁.A))) ?_
    rintro ⟨u, v⟩ hnot
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
    by_cases hv : pw₁.A < |v|
    · simp [pw₁.support_subset v hv]
    · have hv_le : |v| ≤ pw₁.A := le_of_not_gt hv
      have hv_bounds := abs_le.mp hv_le
      have hu_gt : pw₁.A + pw₂.A < |u| := by
        rcases hnot with (hu | hu) | (hv' | hv')
        · rw [abs_of_neg (by linarith [pw₁.hA, pw₂.hA])]; linarith
        · rw [abs_of_pos (by linarith [pw₁.hA, pw₂.hA])]; linarith
        · linarith [hv_bounds.1]
        · linarith [hv_bounds.2]
      have huv_gt : pw₂.A < |u - v| := by
        have htri : |u| ≤ |v| + |u - v| := by
          calc |u| = |v + (u - v)| := by ring_nf
            _ ≤ |v| + |u - v| := abs_add_le v (u - v)
        linarith
      simp [pw₂.support_subset (u - v) huv_gt]
  exact hcont.integrable_of_hasCompactSupport hcs

/-- **General Paley–Wiener Convolution Factorization (Fubini + Translation Invariance):**
For any two `PaleyWienerTestFunction`s `pw₁, pw₂` and any `z : ℂ`:
`(f₁ * f₂)^ (z) = f₁^(z) * f₂^(z)`. -/
theorem loopMellinFourierTransform_weilConvolution_mul
    (pw₁ pw₂ : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (weilConvolution pw₁.f pw₂.f) z =
      loopMellinFourierTransform pw₁.f z * loopMellinFourierTransform pw₂.f z := by
  let g₁ : ℝ → ℂ := fun v => pw₁.f v * Complex.exp (Complex.I * z * (v : ℂ))
  let g₂ : ℝ → ℂ := fun w => pw₂.f w * Complex.exp (Complex.I * z * (w : ℂ))
  have hint : Integrable (fun p : ℝ × ℝ => g₁ p.2 * g₂ (p.1 - p.2)) (volume.prod volume) :=
    pw₁.integrable_convolutionFourierKernel pw₂ z
  calc loopMellinFourierTransform (weilConvolution pw₁.f pw₂.f) z
      = ∫ u : ℝ, (∫ v : ℝ, pw₁.f v * pw₂.f (u - v)) * Complex.exp (Complex.I * z * (u : ℂ)) := rfl
    _ = ∫ u : ℝ, ∫ v : ℝ, (pw₁.f v * pw₂.f (u - v)) * Complex.exp (Complex.I * z * (u : ℂ)) := by
          congr 1; ext u
          exact (MeasureTheory.integral_mul_const _ _).symm
    _ = ∫ u : ℝ, ∫ v : ℝ, g₁ v * g₂ (u - v) := by
          congr 1; ext u; congr 1; ext v
          rw [exp_I_kernel_split z u v]
          dsimp only [g₁, g₂]
          ring
    _ = ∫ v : ℝ, ∫ u : ℝ, g₁ v * g₂ (u - v) :=
          MeasureTheory.integral_integral_swap hint
    _ = ∫ v : ℝ, g₁ v * ∫ u : ℝ, g₂ (u - v) := by
          congr 1; ext v
          exact MeasureTheory.integral_const_mul (g₁ v) (fun u : ℝ => g₂ (u - v))
    _ = ∫ v : ℝ, g₁ v * ∫ w : ℝ, g₂ w := by
          congr 1; ext v
          rw [MeasureTheory.integral_sub_right_eq_self g₂ v]
    _ = (∫ v : ℝ, g₁ v) * ∫ w : ℝ, g₂ w :=
          MeasureTheory.integral_mul_const (∫ w : ℝ, g₂ w) g₁
    _ = loopMellinFourierTransform pw₁.f z * loopMellinFourierTransform pw₂.f z := rfl

/-- **Unconditional Weil Self-Convolution Factorization (`(f * f̃)^ (z) = f̂(z) * (f̃)^ (z)`):**
Specializes `loopMellinFourierTransform_weilConvolution_mul` to `pw₁ = pw` and `pw₂ = pw.involution`. -/
theorem loopMellinFourierTransform_weilSelfConvolution_eq_mul
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (weilSelfConvolution pw.f) z =
      loopMellinFourierTransform pw.f z *
        loopMellinFourierTransform (weilInvolution pw.f) z :=
  loopMellinFourierTransform_weilConvolution_mul pw pw.involution z

/-- **Unconditional `WeilConvolutionAlgebraCert` Constructor for Any `PaleyWienerTestFunction`:** -/
noncomputable def PaleyWienerTestFunction.toWeilConvolutionCertUnconditional
    (pw : PaleyWienerTestFunction) : WeilConvolutionAlgebraCert :=
  pw.toWeilConvolutionCert (loopMellinFourierTransform_weilSelfConvolution_eq_mul pw)

/-- **Unconditional Critical-Line Nonnegativity for Any `PaleyWienerTestFunction`:**
For every `pw : PaleyWienerTestFunction` and every `t : ℝ`,
`(f * f̃)^ (t)` is purely real and nonnegative. -/
theorem PaleyWienerTestFunction.selfConvolution_nonneg_on_critical_line_unconditional
    (pw : PaleyWienerTestFunction) (t : ℝ) :
    (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
      0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re :=
  pw.selfConvolution_nonneg_on_critical_line
    (loopMellinFourierTransform_weilSelfConvolution_eq_mul pw) t

/-- **Unconditional Direct Self-Convolution Explicit Formula & Critical-Line Nonnegativity:**
Discharges `h_conv` completely in `PaleyWienerContourSequence.tendsto_direct_selfConvolution`. -/
theorem PaleyWienerContourSequence.tendsto_direct_selfConvolution_unconditional
    (seq : PaleyWienerContourSequence)
    (pw : PaleyWienerTestFunction)
    (hsmooth : ContDiff ℝ ∞ (weilSelfConvolution pw.f)) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace (weilSelfConvolution pw.f) -
            explicitPrimeOrbitTrace (weilSelfConvolution pw.f))) ∧
    (∀ t : ℝ,
      (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
        0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re) :=
  seq.tendsto_direct_selfConvolution pw hsmooth
    (loopMellinFourierTransform_weilSelfConvolution_eq_mul pw)

/-- **Explicit Norm-Squared Formula on the Real Spectral Axis (`((f * f̃)^(t)).re = ‖f̂(t)‖^2`):** -/
theorem PaleyWienerTestFunction.selfConvolution_transform_real_eq_normSq
    (pw : PaleyWienerTestFunction) (t : ℝ) :
    loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ) =
      ((Complex.normSq (loopMellinFourierTransform pw.f (t : ℂ)) : ℝ) : ℂ) := by
  rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul pw (t : ℂ),
      pw.transform_involution_real t, Complex.mul_conj]

end GeometricSingularityLoop
