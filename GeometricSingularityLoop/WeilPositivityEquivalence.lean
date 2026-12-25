module

public import GeometricSingularityLoop.WeilConvolutionBridge
public import GeometricSingularityLoop.UnifiedSingularityLoopRH

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Weil Positivity Functional Predicate (`W(f * f̃) ≥ 0`):**
Asserts that the Guinand–Weil distribution evaluated on every self-convolution
`weilSelfConvolution f` is purely real and nonnegative. -/
def WeilPositivityHolds (W : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ cert : WeilConvolutionAlgebraCert,
    (W (weilSelfConvolution cert.f)).im = 0 ∧
      0 ≤ (W (weilSelfConvolution cert.f)).re

/-- **Weil Criterion Bridge Structure:**
Encapsulates the equivalence between positivity of the Weil quadratic form
`W(f * f̃) ≥ 0` and critical-strip zero alignment `Re(s) = 1/2`. -/
structure WeilPositivityBridge where
  W : (ℝ → ℂ) → ℂ
  positivity_holds : WeilPositivityHolds W
  rh_of_weil_positivity :
    WeilPositivityHolds W →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- **Unconditional Deduction of `HilbertPolyaBridgeHypotheses` from `WeilPositivityBridge`:** -/
theorem WeilPositivityBridge.toHilbertPolyaBridge
    (b : WeilPositivityBridge) :
    HilbertPolyaBridgeHypotheses where
  critical_strip_zero_on_line := b.rh_of_weil_positivity b.positivity_holds

theorem riemannHypothesis_of_weil_positivity_bridge
    (b : WeilPositivityBridge) :
    _root_.RiemannHypothesis :=
  gsl_canonical_riemann_hypothesis b.toHilbertPolyaBridge

/-- **Bombieri–Lagarias Weil-to-Li Test-Function Family:**
Associates to each order `n ≥ 1` an admissible Weil convolution certificate
`certSeq n` whose self-convolution evaluation `W (weilSelfConvolution (certSeq n).f)`
equals the `n`-th Li coefficient `liSeq n`. -/
structure BombieriLagariasWeilLiBridge where
  W : (ℝ → ℂ) → ℂ
  liSeq : ℕ → ℂ
  certSeq : ℕ → WeilConvolutionAlgebraCert
  weil_eq_li :
    ∀ n : ℕ, 1 ≤ n →
      W (weilSelfConvolution (certSeq n).f) = liSeq n

/-- **Unconditional Deduction of All-Orders Li Positivity from Weil Positivity:**
Proves that if `WeilPositivityHolds b.W` holds, then `b.liSeq n` is purely real
and nonnegative for every `n ≥ 1`. -/
theorem BombieriLagariasWeilLiBridge.toAllOrdersLiPositivity
    (b : BombieriLagariasWeilLiBridge) (hW : WeilPositivityHolds b.W) :
    ∀ n : ℕ, 1 ≤ n → (b.liSeq n).im = 0 ∧ 0 ≤ (b.liSeq n).re := by
  intro n hn
  rw [← b.weil_eq_li n hn]
  exact hW (b.certSeq n)

/-- **Spectral Sum Realization of `spectralTrace` (`∑' n, f̂(spectrum n)`):**
Expresses the operator trace on a test function `F` as the infinite sum of
its Fourier–Mellin transform evaluated across the real eigenvalues `spectrum n`. -/
noncomputable def realSpectrumTrace (spectrum : ℕ → ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, loopMellinFourierTransform F (spectrum n : ℂ)

/-- **Unconditional Weil Positivity of `realSpectrumTrace` (`WeilPositivityHolds`):**
Proves from `WeilConvolutionAlgebraCert.selfConvolution_real_on_line`,
`Complex.im_tsum`, and `tsum_nonneg` that for every `cert : WeilConvolutionAlgebraCert`,
`realSpectrumTrace spectrum (weilSelfConvolution cert.f)` is purely real and nonnegative. -/
theorem realSpectrumTrace_weilPositivityHolds
    (spectrum : ℕ → ℝ)
    (hsummable : ∀ cert : WeilConvolutionAlgebraCert,
      Summable (fun n : ℕ =>
        loopMellinFourierTransform (weilSelfConvolution cert.f) (spectrum n : ℂ))) :
    WeilPositivityHolds (realSpectrumTrace spectrum) := by
  intro cert
  unfold realSpectrumTrace
  refine ⟨?_, ?_⟩
  · rw [Complex.im_tsum (hsummable cert)]
    have hzero :
        (fun n : ℕ =>
          (loopMellinFourierTransform (weilSelfConvolution cert.f) (spectrum n : ℂ)).im) =
        (fun _ : ℕ => (0 : ℝ)) := by
      ext n
      exact (cert.selfConvolution_real_on_line (spectrum n)).1
    rw [hzero, tsum_zero]
  · rw [Complex.re_tsum (hsummable cert)]
    exact tsum_nonneg fun n => (cert.selfConvolution_real_on_line (spectrum n)).2

end GeometricSingularityLoop
