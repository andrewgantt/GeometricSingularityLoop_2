module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import GeometricSingularityLoop.PaleyWienerWeilFunctionalClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology Metric
open scoped ContDiff

/-- **Coordinate Multiplication (`u ↦ I * u * f u`) Preserves `PaleyWienerTestFunction`:** -/
noncomputable def PaleyWienerTestFunction.mulCoord
    (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := fun u => (Complex.I * (u : ℂ)) * pw.f u
  A := pw.A
  hA := pw.hA
  smooth := (contDiff_const.mul Complex.ofRealCLM.contDiff).mul pw.smooth
  support_subset := fun u hu => by rw [pw.support_subset u hu, mul_zero]

/-- Derivative of the exponential kernel with respect to the spectral variable `z : ℂ`. -/
theorem hasDerivAt_fourierKernel_spectral (u : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * w * (u : ℂ)))
      ((Complex.I * (u : ℂ)) * Complex.exp (Complex.I * z * (u : ℂ))) z := by
  have hlin : HasDerivAt (fun w : ℂ => Complex.I * w * (u : ℂ)) (Complex.I * (u : ℂ)) z := by
    have h1 := ((hasDerivAt_id z).const_mul Complex.I).mul_const (u : ℂ)
    simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

/-- **Differentiation Under the Integral Sign for `loopMellinFourierTransform`:**
For every `pw : PaleyWienerTestFunction` and every `z : ℂ`:
`d/dz f̂(z) = (I * u * f)^(z)`. -/
theorem hasDerivAt_loopMellinFourierTransform
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    HasDerivAt (loopMellinFourierTransform pw.f)
      (loopMellinFourierTransform pw.mulCoord.f z) z := by
  let F : ℂ → ℝ → ℂ := fun w u => pw.f u * Complex.exp (Complex.I * w * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u => pw.mulCoord.f u * Complex.exp (Complex.I * w * (u : ℂ))
  let bound : ℝ → ℝ := fun u => ‖pw.mulCoord.f u‖ * Real.exp ((‖z‖ + 1) * pw.A)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume :=
    Filter.Eventually.of_forall fun w => (pw.continuous_fourierIntegrand w).aestronglyMeasurable
  have hF_int : Integrable (F z) volume := pw.integrable_fourierIntegrand z
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    (pw.mulCoord.continuous_fourierIntegrand z).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (pw.mulCoord.smooth.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (pw.mulCoord.hasCompactSupport.norm.mul_right)
  have h_bound :
      ∀ᵐ u ∂volume, ∀ w ∈ Metric.ball z 1, ‖F' w u‖ ≤ bound u := by
    refine Filter.Eventually.of_forall fun u w hw => ?_
    dsimp only [F', bound]
    by_cases hu : pw.A < |u|
    · simp [pw.mulCoord.support_subset u hu]
    · have hu_le : |u| ≤ pw.A := le_of_not_gt hu
      have hw_im : |w.im| ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          _ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + 1 := by linarith
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_fourierKernel_le_of_strip hw_im hu_le) (norm_nonneg _)
  have h_diff :
      ∀ᵐ u ∂volume, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun t => F t u) (F' w u) w := by
    refine Filter.Eventually.of_forall fun u w _ => ?_
    have hk := (hasDerivAt_fourierKernel_spectral u w).const_mul (pw.f u)
    convert hk using 1
    dsimp only [F', PaleyWienerTestFunction.mulCoord]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- **Entireness of the Paley–Wiener Transform (`loopMellinFourierTransform pw.f`):** -/
theorem differentiable_loopMellinFourierTransform (pw : PaleyWienerTestFunction) :
    Differentiable ℂ (loopMellinFourierTransform pw.f) :=
  fun z => (hasDerivAt_loopMellinFourierTransform pw z).differentiableAt

/-- **Entireness in Critical-Strip Coordinates (`s ↦ f̂((s - 1/2) / I)`):** -/
theorem differentiable_loopMellinFourierTransform_spectral (pw : PaleyWienerTestFunction) :
    Differentiable ℂ (fun s : ℂ => loopMellinFourierTransform pw.f (criticalStripToSpectral s)) := by
  have hspec : Differentiable ℂ criticalStripToSpectral := by
    unfold criticalStripToSpectral
    exact (differentiable_id.sub (differentiable_const _)).div_const _
  exact (differentiable_loopMellinFourierTransform pw).comp hspec

/-- **Holomorphicity of `zetaLogDeriv = ζ'/ζ` Away from `s = 1` and Zeros of `ζ`:** -/
theorem differentiableAt_zetaLogDeriv {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ zetaLogDeriv s := by
  unfold zetaLogDeriv
  have hzeta_on : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hderiv_on : DifferentiableOn ℂ (_root_.deriv riemannZeta) {1}ᶜ :=
    hzeta_on.deriv isOpen_compl_singleton
  have hderiv_at : DifferentiableAt ℂ (_root_.deriv riemannZeta) s :=
    hderiv_on.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
  exact hderiv_at.div (differentiableAt_riemannZeta hs1) hz

/-- **Holomorphicity of `weilZetaContourIntegrand pw` Away from `s = 1` and Zeros of `ζ`:** -/
theorem differentiableAt_weilZetaContourIntegrand
    (pw : PaleyWienerTestFunction) {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (weilZetaContourIntegrand pw) s :=
  (differentiableAt_zetaLogDeriv hs1 hz).mul
    ((differentiable_loopMellinFourierTransform_spectral pw) s)

/-- **Cauchy–Goursat Vanishing for `weilZetaContourIntegrand pw` on Zero-Free Boxes:** -/
theorem guinandWeilRectIntegral_weilZetaContourIntegrand_eq_zero
    (box : GuinandWeilBox) (pw : PaleyWienerTestFunction)
    (h_no_pole : ∀ s ∈ box.closedRect, s ≠ 1)
    (h_no_zero : ∀ s ∈ box.closedRect, riemannZeta s ≠ 0) :
    guinandWeilRectIntegral box (weilZetaContourIntegrand pw) = 0 :=
  guinandWeilRectIntegral_eq_zero_of_differentiableOn box fun s hs =>
    (differentiableAt_weilZetaContourIntegrand pw (h_no_pole s hs) (h_no_zero s hs)).differentiableWithinAt

/-- **Schwarz Derivative Reflection Helper:**
If `g : ℂ → ℂ` satisfies `g (conj z) = conj (g z)` everywhere, then
`HasDerivAt g g' z → HasDerivAt g (conj g') (conj z)`. -/
theorem hasDerivAt_conj_of_conj_symm
    {g : ℂ → ℂ} (hconj : ∀ w : ℂ, g (starRingEnd ℂ w) = starRingEnd ℂ (g w))
    {z g' : ℂ} (hg : HasDerivAt g g' z) :
    HasDerivAt g (starRingEnd ℂ g') (starRingEnd ℂ z) := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
  have h_tend :
      Tendsto (fun w : ℂ => starRingEnd ℂ (slope g z (starRingEnd ℂ w)))
        (𝓝[≠] (starRingEnd ℂ z)) (𝓝 (starRingEnd ℂ g')) := by
    refine (hcont.continuousAt.tendsto.comp hg).comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (hcont.tendsto (starRingEnd ℂ z)).mono_left
        (nhdsWithin_le_nhds (s := {starRingEnd ℂ z}ᶜ))
      simpa [Complex.conj_conj] using h1
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [mem_compl_iff, mem_singleton_iff] at hw ⊢
      intro heq
      apply hw
      have := congrArg (starRingEnd ℂ) heq
      simpa [Complex.conj_conj] using this
  refine h_tend.congr fun w => ?_
  simp only [slope_def_field, map_div₀, map_sub, ← hconj, Complex.conj_conj]

/-- **Derived `zetaLogDeriv` Conjugation Symmetry from `riemannZeta_conj`:** -/
theorem zetaLogDeriv_conj_of_riemannZeta_conj
    (hconj : ∀ w : ℂ, riemannZeta (starRingEnd ℂ w) = starRingEnd ℂ (riemannZeta w))
    {s : ℂ} (hs1 : s ≠ 1) :
    zetaLogDeriv (starRingEnd ℂ s) = starRingEnd ℂ (zetaLogDeriv s) := by
  have hd : HasDerivAt riemannZeta (_root_.deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have hd_conj :
      _root_.deriv riemannZeta (starRingEnd ℂ s) =
      starRingEnd ℂ (_root_.deriv riemannZeta s) :=
    (hasDerivAt_conj_of_conj_symm hconj hd).deriv
  unfold zetaLogDeriv
  rw [hd_conj, hconj s, map_div₀]

/-- **Bottom-Edge Norm Equals Top-Edge Norm (`‖(ζ'/ζ)(x - iT)‖ = ‖(ζ'/ζ)(x + iT)‖`):** -/
theorem norm_zetaLogDeriv_bottom_eq_top_of_conj
    (hconj : ∀ w : ℂ, riemannZeta (starRingEnd ℂ w) = starRingEnd ℂ (riemannZeta w))
    {x T : ℝ} (hT : T ≠ 0) :
    ‖zetaLogDeriv ((x : ℂ) + (-T : ℝ) * Complex.I)‖ =
      ‖zetaLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I)‖ := by
  have hs1 : (x : ℂ) + (T : ℝ) * Complex.I ≠ 1 := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    exact hT him
  have hpt :
      (x : ℂ) + (-T : ℝ) * Complex.I =
      starRingEnd ℂ ((x : ℂ) + (T : ℝ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hpt, zetaLogDeriv_conj_of_riemannZeta_conj hconj hs1, Complex.norm_conj]

/-- **Top-Edge-Only Horizontal Contour Bound (`hzeta_bot` Discharged via Schwarz Reflection!):** -/
theorem norm_guinandWeilHorizontalIntegral_zeta_le_of_top
    (hconj : ∀ w : ℂ, riemannZeta (starRingEnd ℂ w) = starRingEnd ℂ (riemannZeta w))
    (box : GuinandWeilBox) (pw : PaleyWienerTestFunction) {C_zeta : ℝ}
    (hC : 0 ≤ C_zeta)
    (hzeta_top : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖zetaLogDeriv ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2) :
    ‖guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)‖ ≤
      (4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
        (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3) :=
  norm_guinandWeilHorizontalIntegral_zeta_le box pw hC
    (fun x hx => by
      rw [norm_zetaLogDeriv_bottom_eq_top_of_conj hconj box.hT.ne']
      exact hzeta_top x hx)
    hzeta_top

end GeometricSingularityLoop
