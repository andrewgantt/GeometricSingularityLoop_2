module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import GeometricSingularityLoop.PaleyWienerHolomorphicity

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- Helper: `conj (n ^ s) = n ^ (conj s)` for every natural number `n : ℕ`. -/
theorem natCast_cpow_conj (n : ℕ) (s : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ s) = (n : ℂ) ^ (starRingEnd ℂ s) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg]
  simp

/-- **Schwarz Reflection of `riemannZeta` on the Convergence Half-Plane `Re(s) > 1`:** -/
theorem riemannZeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hs_conj : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs_conj, zeta_eq_tsum_one_div_nat_cpow hs]
  have hsumm : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have hnorm : Summable (fun n : ℕ => ‖1 / (n : ℂ) ^ s‖) := by
      have heq : (fun n : ℕ => ‖1 / (n : ℂ) ^ s‖) = fun n : ℕ => (n : ℝ) ^ (-s.re) := by
        ext n
        rw [one_div, norm_inv]
        by_cases hn : n = 0
        · subst hn
          have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
          simp [Complex.zero_cpow hs0, Real.zero_rpow (by linarith : -s.re ≠ 0)]
        · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
              Real.rpow_neg (Nat.cast_nonneg n)]
      rw [heq]
      exact Real.summable_nat_rpow.mpr (by linarith)
    exact hnorm.of_norm
  have hmap :
      HasSum (fun n : ℕ => starRingEnd ℂ (1 / (n : ℂ) ^ s))
        (starRingEnd ℂ (∑' n : ℕ, 1 / (n : ℂ) ^ s)) :=
    hsumm.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  rw [← hmap.tsum_eq]
  congr 1
  ext n
  simp only [map_div₀, map_one, natCast_cpow_conj]

/-- **Holomorphicity of the Schwarz Reflection `w ↦ conj (f (conj w))`:** -/
theorem hasDerivAt_conj_comp_conj
    {f : ℂ → ℂ} {z f' : ℂ} (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
  have h_tend :
      Tendsto (fun w : ℂ => starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)))
        (𝓝[≠] z) (𝓝 (starRingEnd ℂ f')) := by
    refine (hcont.continuousAt.tendsto.comp hf).comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (hcont.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [mem_compl_iff, mem_singleton_iff] at hw ⊢
      intro heq
      apply hw
      have := congrArg (starRingEnd ℂ) heq
      simpa [Complex.conj_conj] using this
  refine h_tend.congr fun w => ?_
  simp only [slope_def_field, map_div₀, map_sub, Complex.conj_conj]

/-- **Unconditional Schwarz Reflection for `riemannZeta` on `{1}ᶜ`:**
Proved via the Dirichlet series for `Re(s) > 1` and the Identity Theorem on the
connected punctured plane `ℂ \ {1}`. -/
theorem riemannZeta_conj {s : ℂ} (hs1 : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  let g₁ : ℂ → ℂ := fun w => riemannZeta w
  let g₂ : ℂ → ℂ := fun w => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w))
  have hd₁ : DifferentiableOn ℂ g₁ {1}ᶜ :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hd₂ : DifferentiableOn ℂ g₂ {1}ᶜ := by
    intro w hw
    have hwc : starRingEnd ℂ w ≠ 1 := by
      intro heq
      apply hw
      have := congrArg (starRingEnd ℂ) heq
      simpa [Complex.conj_conj] using this
    exact (hasDerivAt_conj_comp_conj (differentiableAt_riemannZeta hwc).hasDerivAt).differentiableAt.differentiableWithinAt
  have ha₁ : AnalyticOnNhd ℂ g₁ {1}ᶜ :=
    hd₁.analyticOnNhd isOpen_compl_singleton
  have ha₂ : AnalyticOnNhd ℂ g₂ {1}ᶜ :=
    hd₂.analyticOnNhd isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 1).isPreconnected
    rw [Complex.rank_real_complex]
    norm_num
  have hopen_hp : IsOpen {w : ℂ | 1 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hev : g₁ =ᶠ[𝓝 (2 : ℂ)] g₂ := by
    refine Filter.eventuallyEq_of_mem (hopen_hp.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro w hw
    dsimp only [g₁, g₂]
    have h := riemannZeta_conj_of_one_lt_re hw
    rw [h, Complex.conj_conj]
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have heq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ hconn h2mem hev hs1
  dsimp only [g₁, g₂] at heq
  rw [heq, Complex.conj_conj]

/-- **Unconditional Schwarz Reflection for `deriv riemannZeta` on `{1}ᶜ`:** -/
theorem deriv_riemannZeta_conj {s : ℂ} (hs1 : s ≠ 1) :
    _root_.deriv riemannZeta (starRingEnd ℂ s) =
      starRingEnd ℂ (_root_.deriv riemannZeta s) := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hsc : starRingEnd ℂ s ≠ 1 := by
    intro heq
    apply hs1
    have := congrArg (starRingEnd ℂ) heq
    simpa [Complex.conj_conj] using this
  have hd : HasDerivAt riemannZeta (_root_.deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  -- Local version of Schwarz derivative reflection on `{1}ᶜ`:
  have hev :
      (fun w : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w))) =ᶠ[𝓝 (starRingEnd ℂ s)]
      riemannZeta := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hsc) ?_
    intro w hw
    dsimp only
    rw [riemannZeta_conj hw, Complex.conj_conj]
  have hd_conj :
      HasDerivAt (fun w : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)))
        (starRingEnd ℂ (_root_.deriv riemannZeta s)) (starRingEnd ℂ s) :=
    hasDerivAt_conj_comp_conj (f := riemannZeta) (z := starRingEnd ℂ s)
      (by rw [Complex.conj_conj]; exact hd)
  exact (hd_conj.congr_of_eventuallyEq hev.symm).deriv

/-- **Unconditional Schwarz Reflection for `zetaLogDeriv = ζ'/ζ` on `{1}ᶜ`:** -/
theorem zetaLogDeriv_conj {s : ℂ} (hs1 : s ≠ 1) :
    zetaLogDeriv (starRingEnd ℂ s) = starRingEnd ℂ (zetaLogDeriv s) := by
  unfold zetaLogDeriv
  rw [deriv_riemannZeta_conj hs1, riemannZeta_conj hs1, map_div₀]

/-- **Unconditional Bottom-Top Symmetry of `‖ζ'/ζ‖` Along Horizontal Lines (`T ≠ 0`):** -/
theorem norm_zetaLogDeriv_bottom_eq_top {x T : ℝ} (hT : T ≠ 0) :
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
  rw [hpt, zetaLogDeriv_conj hs1, Complex.norm_conj]

/-- **Unconditional Top-Edge-Only Horizontal Contour Bound (No `hconj`, No `hzeta_bot`!):** -/
theorem norm_guinandWeilHorizontalIntegral_zeta_le_of_top_unconditional
    (box : GuinandWeilBox) (pw : PaleyWienerTestFunction) {C_zeta : ℝ}
    (hC : 0 ≤ C_zeta)
    (hzeta_top : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖zetaLogDeriv ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2) :
    ‖guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)‖ ≤
      (4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
        (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3) :=
  norm_guinandWeilHorizontalIntegral_zeta_le box pw hC
    (fun x hx => by
      rw [norm_zetaLogDeriv_bottom_eq_top box.hT.ne']
      exact hzeta_top x hx)
    hzeta_top

/-- **Unconditional Constructor for `PaleyWienerContourSequence` Requiring Only `hzeta_top`:** -/
noncomputable def mkPaleyWienerContourSequenceFromTop
    (box : ℕ → GuinandWeilBox)
    (hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀)
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    (zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (box k))
    (h_cauchy_residue :
      ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilRectIntegral (box k) (weilZetaContourIntegrand pw) =
          finiteZeroSpectralSum pw.f (zeroSet k).zeros -
            (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f))
    (h_vertical_trace :
      ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral (box k) (weilZetaContourIntegrand pw) =
          2 * finiteZeroSpectralSum pw.f (zeroSet k).zeros -
            2 * (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f))
    (C_zeta : ℝ)
    (hC_nonneg : 0 ≤ C_zeta)
    (hzeta_top :
      ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
        ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
          C_zeta * Real.log (box k).T ^ 2) :
    PaleyWienerContourSequence where
  box := box
  hσ_const := hσ_const
  hT_lim := hT_lim
  zeroSet := zeroSet
  h_cauchy_residue := h_cauchy_residue
  h_vertical_trace := h_vertical_trace
  C_zeta := C_zeta
  hC_nonneg := hC_nonneg
  hzeta_bot := fun k x hx => by
    rw [norm_zetaLogDeriv_bottom_eq_top (box k).hT.ne']
    exact hzeta_top k x hx
  hzeta_top := hzeta_top

/-- **Unconditional Conjugation Symmetry of Zeta Zeros (`ζ(ρ) = 0 → ζ(conj ρ) = 0`):** -/
theorem riemannZeta_zero_conj {ρ : ℂ} (h1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    riemannZeta (starRingEnd ℂ ρ) = 0 := by
  rw [riemannZeta_conj h1, hz, map_zero]

/-- **Unconditional Critical-Strip Reflection-Conjugation Symmetry of Zeta Zeros:**
If `0 < ρ.re < 1` and `riemannZeta ρ = 0`, then `riemannZeta (1 - starRingEnd ℂ ρ) = 0`. -/
theorem riemannZeta_zero_one_sub_conj
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    riemannZeta (1 - starRingEnd ℂ ρ) = 0 := by
  have hne1 : ρ ≠ 1 := by
    intro heq; rw [heq] at h1; norm_num at h1
  have hzc : riemannZeta (starRingEnd ℂ ρ) = 0 := riemannZeta_zero_conj hne1 hz
  have hc_re0 : 0 < (starRingEnd ℂ ρ).re := by simpa using h0
  have hc_re1 : (starRingEnd ℂ ρ).re < 1 := by simpa using h1
  have hnot_neg : ∀ n : ℕ, starRingEnd ℂ ρ ≠ -↑n := by
    intro n heq
    have := congrArg Complex.re heq
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne_one_c : starRingEnd ℂ ρ ≠ 1 := by
    intro heq; rw [heq] at hc_re1; norm_num at hc_re1
  rw [riemannZeta_one_sub hnot_neg hne_one_c, hzc, mul_zero]

end GeometricSingularityLoop
