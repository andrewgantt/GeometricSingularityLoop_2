module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GeometricSingularityLoop.LoopMellinTransform
public import GeometricSingularityLoop.ExplicitWeilMaster

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory

/-- **Weil Hermitian Involution (`f̃(u) = conj (f (-u))`):**
Reflects a test function across the origin and takes its complex conjugate. -/
noncomputable def weilInvolution (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  starRingEnd ℂ (f (-u))

/-- Applying `weilInvolution` twice recovers the original test function (`f̃̃ = f`). -/
theorem weilInvolution_involutive (f : ℝ → ℂ) :
    weilInvolution (weilInvolution f) = f := by
  ext u
  unfold weilInvolution
  simp

/-- **Logarithmic Weil Convolution (`(f * g)(u) = ∫ v, f v * g (u - v)`):**
Represents multiplicative Mellin convolution in logarithmic coordinates `u = log x`. -/
noncomputable def weilConvolution (f g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ v : ℝ, f v * g (u - v)

/-- **Weil Hermitian Self-Convolution (`F = f * f̃`):**
Generates the positive-definite quadratic kernel used in Weil's positivity criterion. -/
noncomputable def weilSelfConvolution (f : ℝ → ℂ) : ℝ → ℂ :=
  weilConvolution f (weilInvolution f)

/-- **Norm-Squared Real Positivity (`0 ≤ (z * starRingEnd ℂ z).re`):**
Proves unconditionally that `z * conj z` has zero imaginary part and nonnegative real part. -/
theorem mul_conj_im_eq_zero (z : ℂ) :
    (z * starRingEnd ℂ z).im = 0 := by
  rw [Complex.mul_conj]
  exact Complex.ofReal_im _

theorem mul_conj_re_nonneg (z : ℂ) :
    0 ≤ (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg z

/-- **Admissible Weil Convolution Algebra Package:**
Bundles a test function `f : ℝ → ℂ` with the Fourier–Mellin convolution theorem
`(f * f̃)^ (z) = f̂(z) * (f̃)^ (z)` and real-axis conjugation `(f̃)^ (t) = conj (f̂(t))`. -/
structure WeilConvolutionAlgebraCert where
  f : ℝ → ℂ
  transform_selfConvolution :
    ∀ z : ℂ,
      loopMellinFourierTransform (weilSelfConvolution f) z =
        loopMellinFourierTransform f z *
          loopMellinFourierTransform (weilInvolution f) z
  transform_involution_real :
    ∀ t : ℝ,
      loopMellinFourierTransform (weilInvolution f) (t : ℂ) =
        starRingEnd ℂ (loopMellinFourierTransform f (t : ℂ))

/-- **Critical-Line Nonnegativity of Self-Convolution Transform (`(f * f̃)^ (t) ≥ 0`):**
Proves unconditionally that along the real spectral axis `t : ℝ` (corresponding to
the critical line `s = 1/2 + I * t`), `loopMellinFourierTransform (weilSelfConvolution f) t`
is purely real and nonnegative. -/
theorem WeilConvolutionAlgebraCert.selfConvolution_real_on_line
    (cert : WeilConvolutionAlgebraCert) (t : ℝ) :
    (loopMellinFourierTransform (weilSelfConvolution cert.f) (t : ℂ)).im = 0 ∧
      0 ≤ (loopMellinFourierTransform (weilSelfConvolution cert.f) (t : ℂ)).re := by
  rw [cert.transform_selfConvolution (t : ℂ), cert.transform_involution_real t]
  exact ⟨mul_conj_im_eq_zero _, mul_conj_re_nonneg _⟩

end GeometricSingularityLoop
