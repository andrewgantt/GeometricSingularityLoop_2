module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.MeasureTheory.Group.Integral
public import GeometricSingularityLoop.ContourWeilExplicitFormula
public import GeometricSingularityLoop.WeilConvolutionBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set

/-- **Weil Hermitian Involution Preserves `PaleyWienerTestFunction` (`f̃ ∈ C_c^∞([-A, A])`):**
Reflects `pw.f` across the origin and takes its complex conjugate while keeping the
exact same support radius `pw.A`. -/
noncomputable def PaleyWienerTestFunction.involution
    (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := weilInvolution pw.f
  A := pw.A
  hA := pw.hA
  smooth := Complex.conjCLE.contDiff.comp (pw.smooth.comp contDiff_neg)
  support_subset := by
    intro u hu
    unfold weilInvolution
    rw [pw.support_subset (-u) (by simpa [abs_neg] using hu), map_zero]

/-- **Unconditional Real-Axis Involution Conjugation (`(f̃)^ (t) = conj (f̂(t))`):**
Proves via reflection `u ↦ -u` on `ℝ` (`MeasureTheory.integral_neg_eq_self`) and
commutation of `Complex.conjCLE` with Bochner integration that for every
`pw : PaleyWienerTestFunction` and `t : ℝ`, `(f̃)^ (t) = starRingEnd ℂ (f̂(t))`. -/
theorem PaleyWienerTestFunction.transform_involution_real
    (pw : PaleyWienerTestFunction) (t : ℝ) :
    loopMellinFourierTransform (weilInvolution pw.f) (t : ℂ) =
      starRingEnd ℂ (loopMellinFourierTransform pw.f (t : ℂ)) := by
  unfold loopMellinFourierTransform weilInvolution
  have h_refl :
      (∫ u : ℝ, starRingEnd ℂ (pw.f (-u)) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) =
      ∫ u : ℝ, starRingEnd ℂ (pw.f u) * Complex.exp (Complex.I * (t : ℂ) * ((-u : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1
    ext u
    simp
  rw [h_refl]
  have h_conj_integrand :
      (fun u : ℝ =>
        starRingEnd ℂ (pw.f u) * Complex.exp (Complex.I * (t : ℂ) * ((-u : ℝ) : ℂ))) =
      fun u : ℝ =>
        Complex.conjCLE (pw.f u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
    ext u
    simp only [Complex.conjCLE_apply, map_mul]
    rw [← Complex.exp_conj]
    congr 2
    simp [mul_comm]
  rw [h_conj_integrand, Complex.conjCLE.integral_comp_comm]
  rfl

/-- **Constructing a `WeilConvolutionAlgebraCert` from Any `PaleyWienerTestFunction`
Satisfying Convolution Factorization:** -/
noncomputable def PaleyWienerTestFunction.toWeilConvolutionCert
    (pw : PaleyWienerTestFunction)
    (h_conv : ∀ z : ℂ,
      loopMellinFourierTransform (weilSelfConvolution pw.f) z =
        loopMellinFourierTransform pw.f z *
          loopMellinFourierTransform (weilInvolution pw.f) z) :
    WeilConvolutionAlgebraCert where
  f := pw.f
  transform_selfConvolution := h_conv
  transform_involution_real := pw.transform_involution_real

/-- **Critical-Line Nonnegativity for Paley–Wiener Self-Convolutions:** -/
theorem PaleyWienerTestFunction.selfConvolution_nonneg_on_critical_line
    (pw : PaleyWienerTestFunction)
    (h_conv : ∀ z : ℂ,
      loopMellinFourierTransform (weilSelfConvolution pw.f) z =
        loopMellinFourierTransform pw.f z *
          loopMellinFourierTransform (weilInvolution pw.f) z)
    (t : ℝ) :
    (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
      0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re :=
  (pw.toWeilConvolutionCert h_conv).selfConvolution_real_on_line t

end GeometricSingularityLoop
