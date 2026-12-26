module

public import GeometricSingularityLoop.PaleyWienerArchimedeanIntegrability
public import GeometricSingularityLoop.WeilPositivityEquivalence

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Canonical Paley–Wiener Guinand–Weil Functional (`W(f) = A(f) - P(f)`):** -/
noncomputable def explicitWeilFunctional (pw : PaleyWienerTestFunction) : ℂ :=
  explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f

/-- **Scalar Linearity of `explicitWeilFunctional`:** -/
theorem explicitWeilFunctional_smul (c : ℂ) (pw : PaleyWienerTestFunction) :
    explicitWeilFunctional (pw.smul c) = c * explicitWeilFunctional pw := by
  unfold explicitWeilFunctional
  rw [explicitArchimedeanTrace_smul, explicitPrimeOrbitTrace_smul]
  ring

/-- **Additivity of `explicitWeilFunctional`:** -/
theorem explicitWeilFunctional_add (pw₁ pw₂ : PaleyWienerTestFunction) :
    explicitWeilFunctional (pw₁.add pw₂) =
      explicitWeilFunctional pw₁ + explicitWeilFunctional pw₂ := by
  unfold explicitWeilFunctional
  rw [explicitArchimedeanTrace_add, explicitPrimeOrbitTrace_add]
  ring

/-- **Vanishing at the Zero Test Function (`W(0) = 0`):** -/
theorem explicitWeilFunctional_zero (A : ℝ) (hA : 0 < A) :
    explicitWeilFunctional (PaleyWienerTestFunction.zero A hA) = 0 := by
  have h := explicitWeilFunctional_smul 0 (PaleyWienerTestFunction.zero A hA)
  have heq : (PaleyWienerTestFunction.zero A hA).smul 0 =
      PaleyWienerTestFunction.zero A hA := by
    unfold PaleyWienerTestFunction.smul PaleyWienerTestFunction.zero
    congr
    ext u
    simp
  rw [heq, zero_mul] at h
  exact h

/-- **Hermitian Symmetry of `explicitWeilFunctional` (`W(f̃) = conj (W(f))`):** -/
theorem explicitWeilFunctional_involution (pw : PaleyWienerTestFunction) :
    explicitWeilFunctional pw.involution =
      starRingEnd ℂ (explicitWeilFunctional pw) := by
  unfold explicitWeilFunctional
  change explicitArchimedeanTrace (weilInvolution pw.f) -
      explicitPrimeOrbitTrace (weilInvolution pw.f) = _
  rw [explicitArchimedeanTrace_involution pw,
      explicitPrimeOrbitTrace_involution pw,
      map_sub]

/-- **Unconditional Real-Valuedness of `explicitWeilFunctional` on Self-Convolutions:** -/
theorem explicitWeilFunctional_selfConvolution_im_eq_zero
    (pw : PaleyWienerTestFunction) :
    (explicitWeilFunctional pw.selfConvolveUnconditional).im = 0 :=
  explicitFormulaRHS_selfConvolution_im_eq_zero pw

/-- **Reflection-Conjugation Symmetry in Spectral Coordinates:**
`criticalStripToSpectral (1 - conj s) = conj (criticalStripToSpectral s)`. -/
theorem criticalStripToSpectral_one_sub_conj (s : ℂ) :
    criticalStripToSpectral (1 - starRingEnd ℂ s) =
      starRingEnd ℂ (criticalStripToSpectral s) := by
  unfold criticalStripToSpectral
  apply Complex.ext
  · simp [div_I]
  · simp [div_I]; ring

/-- **Schwarz Reflection of Self-Convolution Transforms (`F̂(conj z) = conj (F̂(z))`):** -/
theorem selfConvolution_transform_conj
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (weilSelfConvolution pw.f) (starRingEnd ℂ z) =
      starRingEnd ℂ (loopMellinFourierTransform (weilSelfConvolution pw.f) z) := by
  have h := pw.selfConvolveUnconditional.transform_involution_conj (starRingEnd ℂ z)
  change loopMellinFourierTransform (weilInvolution (weilSelfConvolution pw.f)) (starRingEnd ℂ z) =
    starRingEnd ℂ (loopMellinFourierTransform (weilSelfConvolution pw.f)
      (starRingEnd ℂ (starRingEnd ℂ z))) at h
  rw [weilInvolution_weilSelfConvolution, Complex.conj_conj] at h
  exact h

/-- **Reality of Finite Zero Spectral Sums Under `ρ ↦ 1 - conj ρ` Symmetry:** -/
theorem finiteZeroSpectralSum_selfConvolution_im_eq_zero_of_symm
    (pw : PaleyWienerTestFunction) {Z : Finset ℂ}
    (hsymm : ∀ ρ ∈ Z, (1 - starRingEnd ℂ ρ) ∈ Z) :
    (finiteZeroSpectralSum (weilSelfConvolution pw.f) Z).im = 0 := by
  have hconj :
      starRingEnd ℂ (finiteZeroSpectralSum (weilSelfConvolution pw.f) Z) =
      finiteZeroSpectralSum (weilSelfConvolution pw.f) Z := by
    unfold finiteZeroSpectralSum
    rw [map_sum]
    have hinv : ∀ ρ : ℂ, (1 - starRingEnd ℂ (1 - starRingEnd ℂ ρ)) = ρ := by
      intro ρ; simp
    refine Finset.sum_bij (fun ρ _ => 1 - starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ; exact hsymm ρ hρ
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg (fun w : ℂ => 1 - starRingEnd ℂ w) heq
      simpa [hinv] using this
    · intro ρ hρ
      exact ⟨1 - starRingEnd ℂ ρ, hsymm ρ hρ, hinv ρ⟩
    · intro ρ _
      rw [criticalStripToSpectral_one_sub_conj, selfConvolution_transform_conj]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Critical-Line Evaluation (`Re(ρ) = 1/2 → F̂(criticalStripToSpectral ρ) = ‖f̂(ρ.im)‖²`):** -/
theorem loopMellinFourierTransform_selfConvolution_of_re_eq_half
    (pw : PaleyWienerTestFunction) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    loopMellinFourierTransform (weilSelfConvolution pw.f) (criticalStripToSpectral ρ) =
      ((Complex.normSq (loopMellinFourierTransform pw.f (ρ.im : ℂ)) : ℝ) : ℂ) := by
  have hspec : criticalStripToSpectral ρ = (ρ.im : ℂ) := by
    apply Complex.ext
    · exact criticalStripToSpectral_re ρ
    · exact (re_eq_half_iff_spectral_im_eq_zero ρ).mp hre
  rw [hspec]
  exact pw.selfConvolution_transform_real_eq_normSq ρ.im

/-- **Critical-Strip Zero Implies Nontrivial Non-Pole Zero of `riemannZeta`:** -/
theorem critical_strip_re_eq_half_of_RH
    (hRH : _root_.RiemannHypothesis)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ρ.re = 1 / 2 := by
  apply hRH ρ hz
  · rintro ⟨n, hn⟩
    have hre : ρ.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]; simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hone
    rw [hone] at h1
    norm_num at h1

/-- **Finite Zero-Sum Nonnegativity Under `RiemannHypothesis`:** -/
theorem finiteZeroSpectralSum_selfConvolution_nonneg_of_RH
    (hRH : _root_.RiemannHypothesis)
    (pw : PaleyWienerTestFunction)
    {Z : Finset ℂ}
    (hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hzero : ∀ ρ ∈ Z, riemannZeta ρ = 0) :
    (finiteZeroSpectralSum (weilSelfConvolution pw.f) Z).im = 0 ∧
      0 ≤ (finiteZeroSpectralSum (weilSelfConvolution pw.f) Z).re := by
  unfold finiteZeroSpectralSum
  refine ⟨?_, ?_⟩
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hre : ρ.re = 1 / 2 :=
      critical_strip_re_eq_half_of_RH hRH (hstrip ρ hρ).1 (hstrip ρ hρ).2 (hzero ρ hρ)
    rw [loopMellinFourierTransform_selfConvolution_of_re_eq_half pw hre, Complex.ofReal_im]
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ => ?_
    have hre : ρ.re = 1 / 2 :=
      critical_strip_re_eq_half_of_RH hRH (hstrip ρ hρ).1 (hstrip ρ hρ).2 (hzero ρ hρ)
    rw [loopMellinFourierTransform_selfConvolution_of_re_eq_half pw hre, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- **Quantitative Single-Zero Lower Bound Under `RiemannHypothesis`:** -/
theorem single_zero_normSq_le_finiteZeroSpectralSum_of_RH
    (hRH : _root_.RiemannHypothesis)
    (pw : PaleyWienerTestFunction)
    {Z : Finset ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ Z)
    (hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hzero : ∀ ρ ∈ Z, riemannZeta ρ = 0) :
    Complex.normSq (loopMellinFourierTransform pw.f (ρ₀.im : ℂ)) ≤
      (finiteZeroSpectralSum (weilSelfConvolution pw.f) Z).re := by
  unfold finiteZeroSpectralSum
  rw [Complex.re_sum]
  have hre₀ : ρ₀.re = 1 / 2 :=
    critical_strip_re_eq_half_of_RH hRH (hstrip ρ₀ hρ₀).1 (hstrip ρ₀ hρ₀).2 (hzero ρ₀ hρ₀)
  have hterm :
      (loopMellinFourierTransform (weilSelfConvolution pw.f) (criticalStripToSpectral ρ₀)).re =
      Complex.normSq (loopMellinFourierTransform pw.f (ρ₀.im : ℂ)) := by
    rw [loopMellinFourierTransform_selfConvolution_of_re_eq_half pw hre₀, Complex.ofReal_re]
  rw [← hterm]
  refine Finset.single_le_sum
    (f := fun ρ => (loopMellinFourierTransform (weilSelfConvolution pw.f) (criticalStripToSpectral ρ)).re)
    (fun ρ hρ => ?_) hρ₀
  have hre := critical_strip_re_eq_half_of_RH hRH (hstrip ρ hρ).1 (hstrip ρ hρ).2 (hzero ρ hρ)
  rw [loopMellinFourierTransform_selfConvolution_of_re_eq_half pw hre, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- **Forward Direction of Weil's Positivity Criterion on `PaleyWienerTestFunction`:**
Given any `PaleyWienerContourSequence` and `_root_.RiemannHypothesis`,
`explicitWeilFunctional (f * f̃)` is purely real and nonnegative for every
smooth compactly supported test function `pw ∈ C_c^∞([-A, A])`. -/
theorem weilPositivity_paleyWiener_of_RH
    (seq : PaleyWienerContourSequence)
    (hRH : _root_.RiemannHypothesis)
    (pw : PaleyWienerTestFunction) :
    (explicitWeilFunctional pw.selfConvolveUnconditional).im = 0 ∧
      0 ≤ (explicitWeilFunctional pw.selfConvolveUnconditional).re := by
  refine ⟨explicitWeilFunctional_selfConvolution_im_eq_zero pw, ?_⟩
  have hlim := (seq.tendsto_selfConvolution_re_explicit_formula pw).1
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
  exact (finiteZeroSpectralSum_selfConvolution_nonneg_of_RH hRH pw
    (seq.zeroSet k).in_critical_strip (seq.zeroSet k).is_zeta_zero).2

/-- **Asymptotic Single-Zero Spectral Lower Bound on `explicitWeilFunctional`:**
If a critical-strip zero `ρ₀` stays enclosed in `(seq.zeroSet k).zeros` for all
sufficiently large `k`, then under RH:
`‖f̂(ρ₀.im)‖² ≤ (explicitWeilFunctional (f * f̃)).re`. -/
theorem single_zero_normSq_le_explicitWeilFunctional_of_RH
    (seq : PaleyWienerContourSequence)
    (hRH : _root_.RiemannHypothesis)
    (pw : PaleyWienerTestFunction)
    {ρ₀ : ℂ}
    (hev : ∀ᶠ k : ℕ in atTop, ρ₀ ∈ (seq.zeroSet k).zeros) :
    Complex.normSq (loopMellinFourierTransform pw.f (ρ₀.im : ℂ)) ≤
      (explicitWeilFunctional pw.selfConvolveUnconditional).re := by
  have hlim := (seq.tendsto_selfConvolution_re_explicit_formula pw).1
  refine ge_of_tendsto hlim ?_
  filter_upwards [hev] with k hk
  exact single_zero_normSq_le_finiteZeroSpectralSum_of_RH hRH pw hk
    (seq.zeroSet k).in_critical_strip (seq.zeroSet k).is_zeta_zero

end GeometricSingularityLoop
