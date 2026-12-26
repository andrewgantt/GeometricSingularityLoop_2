module

public import GeometricSingularityLoop.ExactWeilArchimedeanIdentity

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Exact Guinand–Weil Archimedean + Pole Contribution (`W_pole(f) + W_∞^exact(f)`):** -/
noncomputable def exactExplicitArchimedeanTrace (f : ℝ → ℂ) : ℂ :=
  weilPoleContribution f + exactArchimedeanDensityIntegral f

/-- **Exact Guinand–Weil Explicit Functional (`W^exact(f) = W_pole(f) + W_∞^exact(f) - W_prime(f)`):**
Combines the symmetric pole term `f̂(I/2) + f̂(-I/2)`, the unconditionally evaluated exact
Archimedean density functional (Module 129), and the von Mangoldt prime-orbit trace (Module 119). -/
noncomputable def exactExplicitWeilFunctional (pw : PaleyWienerTestFunction) : ℂ :=
  exactExplicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f

/-- **Hermitian Symmetry of `exactArchimedeanDensityIntegral` Under `weilInvolution`:** -/
theorem exactArchimedeanDensityIntegral_involution (pw : PaleyWienerTestFunction) :
    exactArchimedeanDensityIntegral (weilInvolution pw.f) =
      starRingEnd ℂ (exactArchimedeanDensityIntegral pw.f) := by
  unfold exactArchimedeanDensityIntegral
  have h0 : weilInvolution pw.f 0 = starRingEnd ℂ (pw.f 0) := by
    unfold weilInvolution; simp
  have hint_eq :
      (∫ u : ℝ, exactArchimedeanIntegrand (weilInvolution pw.f) u) =
        starRingEnd ℂ (∫ u : ℝ, exactArchimedeanIntegrand pw.f u) := by
    have hfun :
        (fun u : ℝ => exactArchimedeanIntegrand (weilInvolution pw.f) u) =
        fun u : ℝ => starRingEnd ℂ (exactArchimedeanIntegrand pw.f (-u)) := by
      ext u
      unfold exactArchimedeanIntegrand weilInvolution
      by_cases hu : u = 0
      · subst hu; simp
      · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
        simp only [hu, hnu, ↓reduceIte, abs_neg, neg_zero]
        rw [map_div₀, map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
            Complex.conj_ofReal]
    rw [hfun]
    have hconj := integral_conj (f := fun u : ℝ => exactArchimedeanIntegrand pw.f (-u)) (μ := volume)
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => exactArchimedeanIntegrand pw.f u) volume
    rw [hconj, hneg]
  rw [h0, hint_eq, map_sub, map_mul, map_neg, Complex.conj_ofReal]

/-- **Exact Weil Positivity Criterion on Paley–Wiener Self-Convolutions:** -/
def ExactPaleyWienerWeilPositivity : Prop :=
  ∀ pw : PaleyWienerTestFunction,
    0 ≤ (exactExplicitWeilFunctional pw.selfConvolveUnconditional).re

/-- **Minimal 3-Field Exact Guinand–Weil Bridge (Modules 112–130):**
Permanently discharges ALL of the following unconditionally:
- Width `σ₀ = 1` (`avoidsTrivialGammaPoles_one`, `1/2 < 1 < 5/2`),
- Divergent pigeonhole box heights `T_k → +∞` with `O((log T_k)²)` top & bottom bounds
  (Modules 112, 116, 127),
- Two-sided vertical prime-orbit Fourier inversion to `-explicitPrimeOrbitTrace` (Modules 117–119),
- Horizontal Archimedean contour-shift decay `shiftHorizontalArchimedeanError 1 T_k pw → 0`
  (Modules 125–126),
- Exact critical-line digamma integral evaluation `criticalLineArchimedeanGammaIntegral T_k pw →
  exactArchimedeanDensityIntegral pw.f` (Modules 125, 128–129),
- Pole extraction combining `ζ'/ζ` and `Γℝ'/Γℝ(1 - s)` at `s = 1` into `weilPoleContribution`
  (Modules 123–124).

Only three pure-`riemannZeta` analytic ingredients remain:
1. `hadamard : HadamardLocalPartialFractionCert 1`,
2. `zeroSet : ∀ k, BoxEnclosedZeroSet (pigeonholeBoxSeq hadamard k)`,
3. `h_rect_residue` (simple-pole Cauchy residue identity on each canonical box). -/
structure ExactGuinandWeilBridge where
  hadamard : HadamardLocalPartialFractionCert 1
  zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (pigeonholeBoxSeq hadamard k)
  h_rect_residue :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral (pigeonholeBoxSeq hadamard k) (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f (zeroSet k).zeros -
          loopMellinFourierTransform pw.f (-Complex.I / 2)

/-- **Master Explicit Formula Convergence From the 3-Field `ExactGuinandWeilBridge`:**
Proves unconditionally that `finiteZeroSpectralSum pw.f (e.zeroSet k).zeros →
exactExplicitWeilFunctional pw` for every `pw : PaleyWienerTestFunction`. -/
theorem ExactGuinandWeilBridge.tendsto_explicit_formula
    (e : ExactGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum pw.f (e.zeroSet k).zeros)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw)) := by
  let box := pigeonholeBoxSeq e.hadamard
  have hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀ := fun _ => rfl
  have hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop :=
    tendsto_pigeonholeBoxSeq_T e.hadamard
  have hC_nn : 0 ≤ 2 * e.hadamard.A ^ 2 + 2 * e.hadamard.A + e.hadamard.B := by
    have := e.hadamard.hA; have := e.hadamard.hB; positivity
  have hHoriz := tendsto_normalized_horizontal_zero_of_top_bound
    box hσ_const hT_lim hC_nn
    (fun k x hx => norm_zetaLogDeriv_pigeonholeHeightAtOne_le e.hadamard k hx) pw
  have hPrime :=
    (tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace pw (σ₀ := 1) (by norm_num)).comp hT_lim
  have hPole : Tendsto (fun _ : ℕ => weilPoleContribution pw.f) atTop (𝓝 (weilPoleContribution pw.f)) :=
    tendsto_const_nhds
  have hCrit := tendsto_criticalLineArchimedeanGammaIntegral_exact_comp pw hT_lim
  have hShift := tendsto_shiftHorizontalArchimedeanError_zero_comp pw hT_lim
  have hComb := (((hHoriz.add hPrime).add hPole).add hCrit).sub hShift
  have hlim_eq :
      (0 + -explicitPrimeOrbitTrace pw.f + weilPoleContribution pw.f +
        exactArchimedeanDensityIntegral pw.f) - 0 = exactExplicitWeilFunctional pw := by
    unfold exactExplicitWeilFunctional exactExplicitArchimedeanTrace
    ring
  rw [hlim_eq] at hComb
  refine hComb.congr fun k => ?_
  have hσ_hi : (box k).σ₀ < 5 / 2 := by change (1 : ℝ) < 5 / 2; norm_num
  have hav : avoidsTrivialGammaPoles (box k).σ₀ := avoidsTrivialGammaPoles_one
  have hdecomp := finiteZeroSpectralSum_eq_contour_master_decomposition
    (box k) hσ_hi hav (e.zeroSet k) pw (e.h_rect_residue k pw)
  dsimp only [Function.comp_def]
  exact hdecomp.symm

/-- **Real-Part Self-Convolution Convergence From `ExactGuinandWeilBridge`:** -/
theorem ExactGuinandWeilBridge.tendsto_selfConvolution_re
    (e : ExactGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSum (weilSelfConvolution pw.f) (e.zeroSet k).zeros).re)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw.selfConvolveUnconditional).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (e.tendsto_explicit_formula pw.selfConvolveUnconditional)

/-- **Off-Line Zero Residual Domination Along `ExactGuinandWeilBridge`:** -/
structure ExactOffLineDomination (e : ExactGuinandWeilBridge) : Prop where
  eventually_enclosed :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∀ᶠ k : ℕ in atTop, ρ ∈ (e.zeroSet k).zeros
  residual_upper_bound :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∃ C : ℝ, ∀ a : ℝ, 0 < a →
        ∀ᶠ k : ℕ in atTop,
          ∑ ρ' ∈ (e.zeroSet k).zeros.erase ρ,
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **Top-Level `_root_.RiemannHypothesis` Closure From the 3-Field `ExactGuinandWeilBridge`:**
Derives Mathlib's canonical `_root_.RiemannHypothesis` from the minimal 3-field
`ExactGuinandWeilBridge` (with ALL Archimedean, prime-orbit, horizontal, and pole terms
permanently discharged unconditionally!), together with `ExactPaleyWienerWeilPositivity`
and `ExactOffLineDomination`. -/
theorem riemannHypothesis_of_exactGuinandWeilBridge
    (e : ExactGuinandWeilBridge)
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (hDom : ExactOffLineDomination e) :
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
  have hlim_g := e.tendsto_selfConvolution_re g
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSum (weilSelfConvolution g.f) (e.zeroSet k).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C := by
    filter_upwards [hDom.eventually_enclosed ρ h0 h1 hz hoff, hC a ha_pos] with k hk_mem hk_res
    unfold finiteZeroSpectralSum
    rw [Complex.re_sum]
    have hsplit := Finset.add_sum_erase (e.zeroSet k).zeros
      (fun ρ' => (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit, hg_at_rho]
    linarith
  have hW_le :
      (exactExplicitWeilFunctional g.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C :=
    le_of_tendsto hlim_g hineq_ev
  have hmul : ((|C| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hcancel : ((|C| + 1) / c₀ + 1) * c₀ = |C| + 1 + c₀ := by
    field_simp [ne_of_gt hc₀]
  have hW_neg : (exactExplicitWeilFunctional g.selfConvolveUnconditional).re < 0 := by
    have hC_le : C ≤ |C| := le_abs_self C
    linarith
  have hW_nonneg : 0 ≤ (exactExplicitWeilFunctional g.selfConvolveUnconditional).re := hWeilPos g
  linarith

end GeometricSingularityLoop
