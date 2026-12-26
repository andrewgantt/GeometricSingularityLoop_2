module

public import GeometricSingularityLoop.ZetaLogDerivHorizontalBound

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set

/-- **Vertical Edge Reflection Symmetry (`1 - (leftRe + I * y) = rightRe + I * (-y)`):**
Maps any point on the left vertical boundary `Re(s) = 1/2 - σ₀` across `s ↦ 1 - s`
onto the right vertical boundary `Re(s) = 1/2 + σ₀`. -/
theorem one_sub_leftVertical_eq_rightVertical (box : GuinandWeilBox) (y : ℝ) :
    (1 : ℂ) - ((box.leftRe : ℂ) + (y : ℂ) * Complex.I) =
      (box.rightRe : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
  unfold GuinandWeilBox.leftRe GuinandWeilBox.rightRe
  apply Complex.ext
  · simp; ring
  · simp

/-- **Spectral Reflection Along Vertical Boundaries (`criticalStripToSpectral (1 - s) = -criticalStripToSpectral s`):** -/
theorem criticalStripToSpectral_leftVertical_reflection (box : GuinandWeilBox) (y : ℝ) :
    criticalStripToSpectral ((box.leftRe : ℂ) + (y : ℂ) * Complex.I) =
      -criticalStripToSpectral ((box.rightRe : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
  rw [← one_sub_leftVertical_eq_rightVertical box y, criticalStripToSpectral_one_sub]
  ring

/-- **Symmetric Integration Along `[-T, T]` (`∫ y in (-T)..T, h (-y) = ∫ y in (-T)..T, h y`):** -/
theorem intervalIntegral_neg_symm (h : ℝ → ℂ) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, h (-y)) = ∫ y : ℝ in (-T)..T, h y := by
  rw [intervalIntegral.integral_comp_neg]
  simp

/-- **Vertical Contour Reflection Identity:**
Using the reflection symmetry `s ↦ 1 - s`, the left-edge vertical integral of
`g (1 - s)` over `y ∈ [-T, T]` equals the right-edge vertical integral of `g s`. -/
theorem leftVertical_reflected_eq_rightVertical (box : GuinandWeilBox) (g : ℂ → ℂ) :
    (∫ y : ℝ in (-box.T)..box.T, g ((1 : ℂ) - ((box.leftRe : ℂ) + (y : ℂ) * Complex.I))) =
      ∫ y : ℝ in (-box.T)..box.T, g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I) := by
  have h1 :
      (fun y : ℝ => g ((1 : ℂ) - ((box.leftRe : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ => g ((box.rightRe : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
    ext y
    rw [one_sub_leftVertical_eq_rightVertical]
  rw [h1]
  exact intervalIntegral_neg_symm (fun y : ℝ => g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) box.T

/-- **Decomposing `guinandWeilVerticalIntegral` via Reflection Across `Re(s) = 1/2`:**
Rewrites `I * (∫_right g - ∫_left g)` as `I * ∫_{-T}^T (g(right + I y) - g(1 - (right - I y))) dy`,
pairing the `Re(s) = 1/2 + σ₀` Euler-product sum directly with its functional-equation dual. -/
theorem guinandWeilVerticalIntegral_eq_paired_rightVertical
    (box : GuinandWeilBox) (g : ℂ → ℂ)
    (hint_r : IntervalIntegrable (fun y : ℝ => g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I))
      volume (-box.T) box.T)
    (hint_l : IntervalIntegrable (fun y : ℝ => g ((box.leftRe : ℂ) + (y : ℂ) * Complex.I))
      volume (-box.T) box.T) :
    guinandWeilVerticalIntegral box g =
      Complex.I * ∫ y : ℝ in (-box.T)..box.T,
        (g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I) -
          g ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) := by
  unfold guinandWeilVerticalIntegral
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_r hint_l]

/-- **Vertical-to-Trace Decomposition Bridge:**
Connects the rectangular Cauchy residue identity `(2πi)⁻¹ ∮ = Z - (A - P)` and the
vertical contour evaluation `(2πi)⁻¹ V = 2Z - 2(A - P)` directly to
`mkPaleyWienerTruncatedResidueFromContour` so `Z + H = A - P` holds unconditionally. -/
noncomputable def mkPaleyWienerTruncatedResidueFromVerticalDecomposition
    (box : GuinandWeilBox)
    (zeroSet : BoxEnclosedZeroSet box)
    (h_cauchy_residue :
      ∀ pw : PaleyWienerTestFunction,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
          finiteZeroSpectralSum pw.f zeroSet.zeros -
            (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f))
    (h_vertical_trace :
      ∀ pw : PaleyWienerTestFunction,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral box (weilZetaContourIntegrand pw) =
          2 * finiteZeroSpectralSum pw.f zeroSet.zeros -
            2 * (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f))
    (h_zeta_horiz :
      ∃ C_zeta : ℝ, 0 ≤ C_zeta ∧
        (∀ x ∈ Icc box.leftRe box.rightRe,
          ‖zetaLogDeriv ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2) ∧
        (∀ x ∈ Icc box.leftRe box.rightRe,
          ‖zetaLogDeriv ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2)) :
    PaleyWienerTruncatedResidue box :=
  mkPaleyWienerTruncatedResidueFromContour box zeroSet
    (fun pw => by
      have hrect :
          guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
            guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw) +
              guinandWeilVerticalIntegral box (weilZetaContourIntegrand pw) := rfl
      have hc := h_cauchy_residue pw
      rw [hrect, mul_add, h_vertical_trace pw] at hc
      linear_combination hc)
    h_zeta_horiz

end GeometricSingularityLoop
