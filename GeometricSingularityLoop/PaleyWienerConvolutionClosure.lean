module

public import GeometricSingularityLoop.UnconditionalPaleyWienerContourClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff

/-- **Compact Support Radius Doubling Under Weil Self-Convolution (`supp(f * f̃) ⊆ [-2A, 2A]`):** -/
theorem weilSelfConvolution_support_subset
    (pw : PaleyWienerTestFunction) {u : ℝ} (hu : 2 * pw.A < |u|) :
    weilSelfConvolution pw.f u = 0 := by
  unfold weilSelfConvolution weilConvolution weilInvolution
  have hzero : (fun v : ℝ => pw.f v * starRingEnd ℂ (pw.f (-(u - v)))) = 0 := by
    ext v
    simp only [Pi.zero_apply]
    by_cases hv : pw.A < |v|
    · rw [pw.support_subset v hv, zero_mul]
    · have hv : |v| ≤ pw.A := le_of_not_gt hv
      have huv : pw.A < |-(u - v)| := by
        rw [abs_neg]
        have htri : |u| ≤ |v| + |u - v| := by
          calc |u| = |v + (u - v)| := by ring_nf
            _ ≤ |v| + |u - v| := abs_add_le v (u - v)
        linarith
      rw [pw.support_subset (-(u - v)) huv, map_zero, mul_zero]
  rw [hzero]
  simp

/-- **Self-Convolved Paley–Wiener Test Function Package (`F = f * f̃ ∈ C_c^∞([-2A, 2A])`):** -/
noncomputable def PaleyWienerTestFunction.selfConvolve
    (pw : PaleyWienerTestFunction)
    (hsmooth : ContDiff ℝ ∞ (weilSelfConvolution pw.f)) :
    PaleyWienerTestFunction where
  f := weilSelfConvolution pw.f
  A := 2 * pw.A
  hA := by linarith [pw.hA]
  smooth := hsmooth
  support_subset := fun _ hu => weilSelfConvolution_support_subset pw hu

/-- **Direct Unconditional Paley–Wiener Self-Convolution Explicit Formula:** -/
theorem PaleyWienerContourSequence.tendsto_direct_selfConvolution
    (seq : PaleyWienerContourSequence)
    (pw : PaleyWienerTestFunction)
    (hsmooth : ContDiff ℝ ∞ (weilSelfConvolution pw.f))
    (h_conv : ∀ z : ℂ,
      loopMellinFourierTransform (weilSelfConvolution pw.f) z =
        loopMellinFourierTransform pw.f z *
          loopMellinFourierTransform (weilInvolution pw.f) z) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace (weilSelfConvolution pw.f) -
            explicitPrimeOrbitTrace (weilSelfConvolution pw.f))) ∧
    (∀ t : ℝ,
      (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
        0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re) :=
  seq.tendsto_selfConvolution_explicit_formula pw (pw.selfConvolve hsmooth) rfl h_conv

end GeometricSingularityLoop
