module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import GeometricSingularityLoop.PaleyWienerConvolutionFactorization

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology
open scoped Convolution ContDiff

/-- Exact identification of `weilConvolution` with Mathlib's `MeasureTheory.convolution`
under complex multiplication `ContinuousLinearMap.mul ℝ ℂ`. -/
theorem weilConvolution_eq_convolution (f g : ℝ → ℂ) :
    weilConvolution f g = f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g := by
  ext u
  rfl

/-- **Compact Support Radius Additivity Under Weil Convolution (`supp(f₁ * f₂) ⊆ [-(A₁+A₂), A₁+A₂]`):** -/
theorem weilConvolution_support_subset
    (pw₁ pw₂ : PaleyWienerTestFunction) {u : ℝ} (hu : pw₁.A + pw₂.A < |u|) :
    weilConvolution pw₁.f pw₂.f u = 0 := by
  unfold weilConvolution
  have hzero : (fun v : ℝ => pw₁.f v * pw₂.f (u - v)) = 0 := by
    ext v
    simp only [Pi.zero_apply]
    by_cases hv : pw₁.A < |v|
    · rw [pw₁.support_subset v hv, zero_mul]
    · have hv_le : |v| ≤ pw₁.A := le_of_not_gt hv
      have huv : pw₂.A < |u - v| := by
        have htri : |u| ≤ |v| + |u - v| := by
          calc |u| = |v + (u - v)| := by ring_nf
            _ ≤ |v| + |u - v| := abs_add_le v (u - v)
        linarith
      rw [pw₂.support_subset (u - v) huv, mul_zero]
  rw [hzero]
  simp

/-- **Unconditional Smoothness of Weil Convolution (`f₁ * f₂ ∈ C^∞(ℝ, ℂ)`):** -/
theorem PaleyWienerTestFunction.contDiff_weilConvolution
    (pw₁ pw₂ : PaleyWienerTestFunction) :
    ContDiff ℝ ∞ (weilConvolution pw₁.f pw₂.f) := by
  rw [weilConvolution_eq_convolution]
  exact pw₂.hasCompactSupport.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ)
    pw₁.smooth.continuous.locallyIntegrable
    pw₂.smooth

/-- **Unconditional Smoothness of Weil Self-Convolution (`f * f̃ ∈ C^∞(ℝ, ℂ)`):** -/
theorem PaleyWienerTestFunction.contDiff_weilSelfConvolution
    (pw : PaleyWienerTestFunction) :
    ContDiff ℝ ∞ (weilSelfConvolution pw.f) :=
  pw.contDiff_weilConvolution pw.involution

/-- **Closed Binary Convolution on `PaleyWienerTestFunction` (`f₁ * f₂ ∈ C_c^∞([-(A₁+A₂), A₁+A₂])`):** -/
noncomputable def PaleyWienerTestFunction.convolve
    (pw₁ pw₂ : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := weilConvolution pw₁.f pw₂.f
  A := pw₁.A + pw₂.A
  hA := by linarith [pw₁.hA, pw₂.hA]
  smooth := pw₁.contDiff_weilConvolution pw₂
  support_subset := fun _ hu => weilConvolution_support_subset pw₁ pw₂ hu

/-- **Unconditional Self-Convolution on `PaleyWienerTestFunction` (`f * f̃ ∈ C_c^∞([-2A, 2A])`):**
Eliminates the `hsmooth` hypothesis from `PaleyWienerTestFunction.selfConvolve`. -/
noncomputable def PaleyWienerTestFunction.selfConvolveUnconditional
    (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction :=
  pw.selfConvolve pw.contDiff_weilSelfConvolution

/-- **Commutativity of Weil Convolution (`f * g = g * f`):** -/
theorem weilConvolution_comm (f g : ℝ → ℂ) :
    weilConvolution f g = weilConvolution g f := by
  ext u
  unfold weilConvolution
  have h := MeasureTheory.integral_sub_left_eq_self (μ := volume)
    (fun w : ℝ => f w * g (u - w)) u
  simp only [sub_sub_cancel] at h
  rw [← h]
  congr 1
  ext w
  ring

/-- **Involution Anti-Homomorphism (`(f * g)~ = g~ * f~`):** -/
theorem weilInvolution_weilConvolution (f g : ℝ → ℂ) :
    weilInvolution (weilConvolution f g) =
      weilConvolution (weilInvolution g) (weilInvolution f) := by
  ext u
  unfold weilInvolution weilConvolution
  have hconj := Complex.conjCLE.integral_comp_comm (μ := volume)
    (fun v : ℝ => f v * g (-u - v))
  change Complex.conjCLE (∫ v : ℝ, f v * g (-u - v)) =
    ∫ w : ℝ, starRingEnd ℂ (g (-w)) * starRingEnd ℂ (f (-(u - w)))
  rw [← hconj]
  rw [← MeasureTheory.integral_sub_right_eq_self
    (fun v : ℝ => Complex.conjCLE (f v * g (-u - v))) u]
  congr 1
  ext w
  simp only [Complex.conjCLE_apply, map_mul]
  have h1 : -u - (w - u) = -w := by ring
  have h2 : w - u = -(u - w) := by ring
  rw [h1, h2, mul_comm]

/-- **Hermitian Self-Adjointness of Weil Self-Convolution (`(f * f̃)~ = f * f̃`):** -/
theorem weilInvolution_weilSelfConvolution (f : ℝ → ℂ) :
    weilInvolution (weilSelfConvolution f) = weilSelfConvolution f := by
  unfold weilSelfConvolution
  rw [weilInvolution_weilConvolution, weilInvolution_involutive, weilConvolution_comm]

/-- **Fully Unconditional Self-Convolution Explicit Formula & Critical-Line Nonnegativity:**
Discharges both `hsmooth` and `h_conv` completely! -/
theorem PaleyWienerContourSequence.tendsto_selfConvolution_fully_unconditional
    (seq : PaleyWienerContourSequence) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace (weilSelfConvolution pw.f) -
            explicitPrimeOrbitTrace (weilSelfConvolution pw.f))) ∧
    (∀ t : ℝ,
      (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
        0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re) :=
  seq.tendsto_direct_selfConvolution_unconditional pw pw.contDiff_weilSelfConvolution

end GeometricSingularityLoop
