module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GeometricSingularityLoop.ZetaFunctionalBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory

/-- **Spectral-to-Critical-Strip Coordinate Map (`z ↦ 1/2 + I * z`):** -/
noncomputable def spectralToCriticalStrip (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * z

/-- **Critical-Strip-to-Spectral Coordinate Map (`s ↦ (s - 1/2) / I`):** -/
noncomputable def criticalStripToSpectral (s : ℂ) : ℂ :=
  (s - (1 / 2 : ℂ)) / Complex.I

/-- Left-inverse identity: `criticalStripToSpectral (spectralToCriticalStrip z) = z`. -/
theorem criticalStripToSpectral_spectralToCriticalStrip (z : ℂ) :
    criticalStripToSpectral (spectralToCriticalStrip z) = z := by
  unfold criticalStripToSpectral spectralToCriticalStrip
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Right-inverse identity: `spectralToCriticalStrip (criticalStripToSpectral s) = s`. -/
theorem spectralToCriticalStrip_criticalStripToSpectral (s : ℂ) :
    spectralToCriticalStrip (criticalStripToSpectral s) = s := by
  unfold spectralToCriticalStrip criticalStripToSpectral
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- **Critical-Line Characterization (`Re(s) = 1/2 ↔ Im(criticalStripToSpectral s) = 0`):** -/
theorem re_eq_half_iff_spectral_im_eq_zero (s : ℂ) :
    s.re = 1 / 2 ↔ (criticalStripToSpectral s).im = 0 := by
  unfold criticalStripToSpectral
  rw [div_I]
  simp
  constructor <;> intro h <;> linarith

/-- **Reflection Symmetry in Spectral Coordinates (`s ↦ 1 - s` corresponds to `z ↦ -z`):** -/
theorem criticalStripToSpectral_one_sub (s : ℂ) :
    criticalStripToSpectral (1 - s) = -criticalStripToSpectral s := by
  unfold criticalStripToSpectral
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- **Bilateral Fourier–Mellin Test-Function Transform (`f̂(z) = ∫ u, f(u) * exp(I * z * u)`):** -/
noncomputable def loopMellinFourierTransform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

/-- **Parity Inversion Under `z ↦ -z`:** -/
theorem loopMellinFourierTransform_neg_kernel (f : ℝ → ℂ) (z : ℂ) (u : ℝ) :
    f u * Complex.exp (Complex.I * (-z) * (u : ℂ)) =
      f u * Complex.exp (Complex.I * z * ((-u : ℝ) : ℂ)) := by
  congr 2
  push_cast
  ring

end GeometricSingularityLoop
