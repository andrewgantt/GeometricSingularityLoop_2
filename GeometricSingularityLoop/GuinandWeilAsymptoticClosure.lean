module

public import GeometricSingularityLoop.DigammaContourShiftToCriticalLine

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Exact Pole-Splitting Balance on Any `GuinandWeilBox` Avoiding Trivial Gamma Poles:**
Combines `guinandWeilRectIntegral = H + V`, Module 120 (`normalized_guinandWeilVerticalIntegral_eq_prime_add_archimedean`),
and Module 123 (`verticalArchimedeanGammaIntegral_contour_shift_to_criticalLine`) to show
unconditionally that for any `box` with `1/2 < box.σ₀ < 5/2` and `avoidsTrivialGammaPoles box.σ₀`,
if `(2πi)⁻¹ R = Z - f̂(-I/2)`, then:
`Z = (2πi)⁻¹ H + (two-sided prime-orbit vertical integral) + weilPoleContribution pw.f + criticalLineArchimedeanGammaIntegral - shiftHorizontalArchimedeanError`. -/
theorem finiteZeroSpectralSum_eq_contour_master_decomposition
    (box : GuinandWeilBox) (hσ₀_hi : box.σ₀ < 5 / 2)
    (hav : avoidsTrivialGammaPoles box.σ₀)
    (zeroSet : BoxEnclosedZeroSet box) (pw : PaleyWienerTestFunction)
    (h_rect :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f zeroSet.zeros -
          loopMellinFourierTransform pw.f (-Complex.I / 2)) :
    finiteZeroSpectralSum pw.f zeroSet.zeros =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw) +
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw.reflect (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      weilPoleContribution pw.f +
      criticalLineArchimedeanGammaIntegral box.T pw -
      shiftHorizontalArchimedeanError box.σ₀ box.T pw := by
  have hrect_split :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilVerticalIntegral box (weilZetaContourIntegrand pw) := by
    unfold guinandWeilRectIntegral
    ring
  have hV := normalized_guinandWeilVerticalIntegral_eq_prime_add_archimedean box hav pw
  have hShift := verticalArchimedeanGammaIntegral_contour_shift_to_criticalLine
    box.hσ₀ hσ₀_hi box.hT pw
  unfold weilPoleContribution
  rw [hrect_split, hV, hShift] at h_rect
  linear_combination -h_rect

/-- **Horizontal Contour Vanishing Along Any Pigeonhole Box Sequence:**
Combines Module 97 (`tendsto_log_sq_mul_inv_cube_atTop`) and Module 112
(`norm_guinandWeilHorizontalIntegral_zeta_le_of_top_unconditional`) to prove
unconditionally that `(2πi)⁻¹ H_k → 0` as `k → ∞`. -/
theorem tendsto_normalized_horizontal_zero_of_top_bound
    (box : ℕ → GuinandWeilBox)
    (hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀)
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    {C_zeta : ℝ} (hC : 0 ≤ C_zeta)
    (hzeta_top : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
        C_zeta * Real.log (box k).T ^ 2)
    (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilHorizontalIntegral (box k) (weilZetaContourIntegrand pw))
      atTop (𝓝 0) := by
  have hdecay :
      Tendsto
        (fun k : ℕ =>
          ((2 * Real.pi)⁻¹ * (4 * (box 0).σ₀ * C_zeta) * pw.stripDecayConst (box 0).σ₀ 3) *
            (Real.log (box k).T ^ 2 * (box k).T⁻¹ ^ 3))
        atTop (𝓝 0) := by
    have h0 := tendsto_log_sq_mul_inv_cube_atTop.comp hT_lim
    simpa only [Function.comp_def, mul_zero] using h0.const_mul
      ((2 * Real.pi)⁻¹ * (4 * (box 0).σ₀ * C_zeta) * pw.stripDecayConst (box 0).σ₀ 3)
  refine squeeze_zero_norm (fun k => ?_) hdecay
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hbound := norm_guinandWeilHorizontalIntegral_zeta_le_of_top_unconditional
    (box k) pw hC (hzeta_top k)
  rw [hσ_const k] at hbound
  have hpi_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ * ‖guinandWeilHorizontalIntegral (box k) (weilZetaContourIntegrand pw)‖
      ≤ (2 * Real.pi)⁻¹ *
          ((4 * (box 0).σ₀ * C_zeta) * Real.log (box k).T ^ 2 *
            (pw.stripDecayConst (box 0).σ₀ 3 * (box k).T⁻¹ ^ 3)) :=
        mul_le_mul_of_nonneg_left hbound hpi_nn
    _ = (2 * Real.pi)⁻¹ * (4 * (box 0).σ₀ * C_zeta) * pw.stripDecayConst (box 0).σ₀ 3 *
          (Real.log (box k).T ^ 2 * (box k).T⁻¹ ^ 3) := by ring

/-- **Minimal Asymptotic Guinand–Weil Bridge (Canonical Width `σ₀ = 1`):**
Packages ONLY the remaining classical analytic inputs after Modules 96–123 have
unconditionally discharged:
- Schwarz reflection `hzeta_bot` (Module 112),
- Pigeonhole horizontal `log² T` bound from `HadamardLocalPartialFractionCert 1` (Module 116),
- Right-vertical & reflected Fourier inversion to `-explicitPrimeOrbitTrace` (Modules 117–119),
- Contour shift to `Re(s) = 1/2` extracting `f̂(I/2)` + `weilPoleContribution` (Modules 120–123),
- Leading `-f(0) * log π` term of `archimedeanDensityIntegral` (Module 121). -/
structure AsymptoticGuinandWeilBridge where
  box : ℕ → GuinandWeilBox
  hσ_one : ∀ k : ℕ, (box k).σ₀ = 1
  hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop
  C_zeta : ℝ
  hC_nonneg : 0 ≤ C_zeta
  hzeta_top :
    ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
        C_zeta * Real.log (box k).T ^ 2
  zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (box k)
  h_rect_residue :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral (box k) (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f (zeroSet k).zeros -
          loopMellinFourierTransform pw.f (-Complex.I / 2)
  h_shift_horiz_zero :
    ∀ pw : PaleyWienerTestFunction,
      Tendsto (fun k : ℕ => shiftHorizontalArchimedeanError 1 (box k).T pw) atTop (𝓝 0)
  h_crit_arch :
    ∀ pw : PaleyWienerTestFunction,
      Tendsto (fun k : ℕ => criticalLineArchimedeanGammaIntegral (box k).T pw) atTop
        (𝓝 (archimedeanDensityIntegral pw.f))

/-- **Master Asymptotic Explicit Formula Convergence From `AsymptoticGuinandWeilBridge`:**
Proves unconditionally that `finiteZeroSpectralSum pw.f (bridge.zeroSet k).zeros → explicitWeilFunctional pw`
for every `pw : PaleyWienerTestFunction`. -/
theorem AsymptoticGuinandWeilBridge.tendsto_explicit_formula
    (b : AsymptoticGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum pw.f (b.zeroSet k).zeros)
      atTop
      (𝓝 (explicitWeilFunctional pw)) := by
  have hσ_const : ∀ k : ℕ, (b.box k).σ₀ = (b.box 0).σ₀ := fun k => by
    rw [b.hσ_one k, b.hσ_one 0]
  have hHoriz := tendsto_normalized_horizontal_zero_of_top_bound
    b.box hσ_const b.hT_lim b.hC_nonneg b.hzeta_top pw
  have hPrime :=
    (tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace pw (σ₀ := 1) (by norm_num)).comp b.hT_lim
  have hPole : Tendsto (fun _ : ℕ => weilPoleContribution pw.f) atTop (𝓝 (weilPoleContribution pw.f)) :=
    tendsto_const_nhds
  have hCrit := b.h_crit_arch pw
  have hShift := b.h_shift_horiz_zero pw
  have hComb := (((hHoriz.add hPrime).add hPole).add hCrit).sub hShift
  have hlim_eq :
      (0 + -explicitPrimeOrbitTrace pw.f + weilPoleContribution pw.f +
        archimedeanDensityIntegral pw.f) - 0 = explicitWeilFunctional pw := by
    unfold explicitWeilFunctional explicitArchimedeanTrace
    ring
  rw [hlim_eq] at hComb
  refine hComb.congr fun k => ?_
  have hσ_hi : (b.box k).σ₀ < 5 / 2 := by rw [b.hσ_one k]; norm_num
  have hav : avoidsTrivialGammaPoles (b.box k).σ₀ := by
    rw [b.hσ_one k]; exact avoidsTrivialGammaPoles_one
  have hdecomp := finiteZeroSpectralSum_eq_contour_master_decomposition
    (b.box k) hσ_hi hav (b.zeroSet k) pw (b.h_rect_residue k pw)
  dsimp only [Function.comp_def]
  rw [b.hσ_one k] at hdecomp
  exact hdecomp.symm

/-- **Real-Part Self-Convolution Convergence From `AsymptoticGuinandWeilBridge`:** -/
theorem AsymptoticGuinandWeilBridge.tendsto_selfConvolution_re
    (b : AsymptoticGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSum (weilSelfConvolution pw.f) (b.zeroSet k).zeros).re)
      atTop
      (𝓝 (explicitWeilFunctional pw.selfConvolveUnconditional).re) := by
  have h := b.tendsto_explicit_formula pw.selfConvolveUnconditional
  exact Complex.continuous_re.continuousAt.tendsto.comp h

/-- **Off-Line Zero Residual Domination Along `AsymptoticGuinandWeilBridge`:** -/
structure AsymptoticOffLineDomination (b : AsymptoticGuinandWeilBridge) : Prop where
  eventually_enclosed :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∀ᶠ k : ℕ in atTop, ρ ∈ (b.zeroSet k).zeros
  residual_upper_bound :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∃ C : ℝ, ∀ a : ℝ, 0 < a →
        ∀ᶠ k : ℕ in atTop,
          ∑ ρ' ∈ (b.zeroSet k).zeros.erase ρ,
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **Top-Level Asymptotic Guinand–Weil Closure Theorem (`_root_.RiemannHypothesis`):**
Derives Mathlib's canonical `_root_.RiemannHypothesis` directly from
`AsymptoticGuinandWeilBridge`, `PaleyWienerWeilPositivity`, and `AsymptoticOffLineDomination`,
unifying Modules 96–124 into a single end-to-end closure endpoint. -/
theorem riemannHypothesis_of_asymptoticGuinandWeilBridge
    (b : AsymptoticGuinandWeilBridge)
    (hWeilPos : PaleyWienerWeilPositivity)
    (hDom : AsymptoticOffLineDomination b) :
    _root_.RiemannHypothesis := by
  refine gsl_canonical_riemann_hypothesis ⟨?_⟩
  intro ρ h0 h1 hz
  by_contra hoff
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by intro h0'; dsimp only [β] at h0'; apply hoff; linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  have hpw0_r :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  obtain ⟨C, hC⟩ := hDom.residual_upper_bound ρ h0 h1 hz hoff
  obtain ⟨a, ha_pos, ha⟩ := exists_shift_sinh_sq_gt hβ ((|C| + 1) / c₀ + 1)
  let g : PaleyWienerTestFunction := canonicalOffLineInterferometer ρ a
  have hg_at_rho :
      (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ)).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    change (loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
      (criticalStripToSpectral ρ)).re = _
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re = _
    rw [hpw0_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlim_g := b.tendsto_selfConvolution_re g
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSum (weilSelfConvolution g.f) (b.zeroSet k).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C := by
    filter_upwards [hDom.eventually_enclosed ρ h0 h1 hz hoff, hC a ha_pos] with k hk_mem hk_res
    unfold finiteZeroSpectralSum
    rw [Complex.re_sum]
    have hsplit := Finset.add_sum_erase (b.zeroSet k).zeros
      (fun ρ' => (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit, hg_at_rho]
    linarith
  have hW_le :
      (explicitWeilFunctional g.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C :=
    le_of_tendsto hlim_g hineq_ev
  have hmul : ((|C| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hsimp : ((|C| + 1) / c₀ + 1) * c₀ = |C| + 1 + c₀ := by
    field_simp [hc₀.ne']
  rw [hsimp] at hmul
  have hneg : (explicitWeilFunctional g.selfConvolveUnconditional).re < 0 := by
    linarith [le_abs_self C]
  linarith [hWeilPos g]

end GeometricSingularityLoop
