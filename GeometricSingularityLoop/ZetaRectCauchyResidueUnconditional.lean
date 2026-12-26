module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.Order
public import GeometricSingularityLoop.ZetaZeroIsolatedFinsetEnclosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Non-Vanishing of `zetaMulSubOne` on the Closed Right Half-Plane `Re(s) ≥ 1`:**
Combines `zetaMulSubOne 1 = 1` with Mathlib's `riemannZeta_ne_zero_of_one_le_re`. -/
theorem zetaMulSubOne_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    zetaMulSubOne s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · rw [zetaMulSubOne_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- **Non-Vanishing of `Complex.Gammaℝ s` on `-1 < Re(s)` Away From `s = 0`:** -/
theorem Gammaℝ_ne_zero_of_neg_one_lt_re_ne_zero {s : ℂ} (hre : -1 < s.re) (hs0 : s ≠ 0) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  apply mul_ne_zero
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  · refine Complex.Gamma_ne_zero fun m hEq => ?_
    cases m with
    | zero =>
      have : s = 0 := by
        have h0 : s / 2 = 0 := by simpa using hEq
        exact (div_eq_zero_iff.mp h0).resolve_right two_ne_zero
      exact hs0 this
    | succ k =>
      have h := congrArg Complex.re hEq
      simp only [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_add, Nat.cast_one,
        Complex.add_re, Complex.natCast_re, Complex.one_re] at h
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith

/-- **Non-Vanishing of `zetaMulSubOne` on the Left Strip `-1 < Re(s) ≤ 0`:**
Uses `riemannZeta_zero = -1/2` at `s = 0` and the functional equation
`completedRiemannZeta (1 - s) = completedRiemannZeta s` together with
`riemannZeta_ne_zero_of_one_le_re` for `s ≠ 0`. -/
theorem zetaMulSubOne_ne_zero_of_neg_one_lt_re_le_zero
    {s : ℂ} (hlo : -1 < s.re) (hhi : s.re ≤ 0) :
    zetaMulSubOne s ≠ 0 := by
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [zetaMulSubOne_of_ne_one hs1]
  refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [riemannZeta_zero]
    norm_num
  · rw [riemannZeta_def_of_ne_zero hs0]
    have hGs : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_neg_one_lt_re_ne_zero hlo hs0
    have h1s_re : 1 ≤ (1 - s).re := by simp; linarith
    have h1s0 : 1 - s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hz1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re
    have hcomp_ne : completedRiemannZeta s ≠ 0 := by
      rw [← completedRiemannZeta_one_sub s]
      have hrel := riemannZeta_def_of_ne_zero h1s0
      intro h0
      rw [h0, zero_div] at hrel
      exact hz1s hrel
    exact div_ne_zero hcomp_ne hGs

/-- **Exact Analytic Zero Multiplicity of `riemannZeta` (via Entire `zetaMulSubOne`):** -/
noncomputable def zetaZeroOrder (ρ : ℂ) : ℕ :=
  analyticOrderNatAt zetaMulSubOne ρ

/-- **Finite Analytic Order of `zetaMulSubOne` at Every Point `z : ℂ`:** -/
theorem analyticOrderAt_zetaMulSubOne_ne_top (z : ℂ) :
    analyticOrderAt zetaMulSubOne z ≠ ⊤ := by
  rw [ne_eq, analyticOrderAt_eq_top]
  intro hzero
  have h1 := analyticOnNhd_zetaMulSubOne.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) hzero (mem_univ (1 : ℂ))
  simp at h1

/-- **Positivity of `zetaZeroOrder ρ` (`1 ≤ zetaZeroOrder ρ`) at Every Critical-Strip Zero:** -/
theorem zetaZeroOrder_pos_of_zero {ρ : ℂ} (_h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    1 ≤ zetaZeroOrder ρ := by
  have ha : AnalyticAt ℂ zetaMulSubOne ρ := analyticOnNhd_zetaMulSubOne ρ (mem_univ ρ)
  have hne_top := analyticOrderAt_zetaMulSubOne_ne_top ρ
  have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hgz : zetaMulSubOne ρ = 0 := by rw [zetaMulSubOne_of_ne_one hρ1, hz, mul_zero]
  have hne0 : analyticOrderAt zetaMulSubOne ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    push Not
    exact ⟨ha, hgz⟩
  have hcast : (zetaZeroOrder ρ : ℕ∞) = analyticOrderAt zetaMulSubOne ρ :=
    Nat.cast_analyticOrderNatAt hne_top
  have hnat_ne0 : zetaZeroOrder ρ ≠ 0 := by
    intro h0'
    apply hne0
    rw [← hcast, h0', Nat.cast_zero]
  exact Nat.one_le_iff_ne_zero.mpr hnat_ne0

/-- **Exact Local Logarithmic-Derivative Principal Part of `zetaMulSubOne` at Every Point `z : ℂ`:**
At every `z : ℂ`, there exists a function `H` analytic at `z` such that on a punctured
neighborhood `𝓝[≠] z`,
`deriv zetaMulSubOne s / zetaMulSubOne s - (zetaZeroOrder z : ℂ) * (s - z)⁻¹ = H s`. -/
theorem exists_analyticAt_logDeriv_zetaMulSubOne_sub_pole (z : ℂ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧
      ∀ᶠ s : ℂ in 𝓝[≠] z,
        _root_.deriv zetaMulSubOne s / zetaMulSubOne s -
          (zetaZeroOrder z : ℂ) * (s - z)⁻¹ = H s := by
  have ha : AnalyticAt ℂ zetaMulSubOne z := analyticOnNhd_zetaMulSubOne z (mem_univ z)
  have hne_top := analyticOrderAt_zetaMulSubOne_ne_top z
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hne_top
  refine ⟨fun s => _root_.deriv g s / g s, hg_an.deriv.div hg_an hg_ne, ?_⟩
  have hg_an_ev : ∀ᶠ s in 𝓝 z, AnalyticAt ℂ g s := hg_an.eventually_analyticAt
  have hg_ne_ev : ∀ᶠ s in 𝓝 z, g s ≠ 0 := hg_an.continuousAt.eventually_ne hg_ne
  have hfg_nhds : ∀ᶠ s in 𝓝 z, zetaMulSubOne =ᶠ[𝓝 s] fun w => (w - z) ^ zetaZeroOrder z * g w := by
    have hfg' : zetaMulSubOne =ᶠ[𝓝 z] fun w => (w - z) ^ zetaZeroOrder z * g w :=
      hfg.mono fun w hw => by simpa [smul_eq_mul, zetaZeroOrder] using hw
    exact hfg'.eventuallyEq_nhds
  have hcomb := (hfg_nhds.and (hg_an_ev.and hg_ne_ev)).filter_mono
    (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
  filter_upwards [hcomb, self_mem_nhdsWithin] with s ⟨hs_eq, hs_an, hs_gne⟩ hsz
  have hs_sub : s - z ≠ 0 := sub_ne_zero.mpr hsz
  have hval : zetaMulSubOne s = (s - z) ^ zetaZeroOrder z * g s := hs_eq.self_of_nhds
  have hderiv :
      _root_.deriv zetaMulSubOne s =
        (zetaZeroOrder z : ℂ) * (s - z) ^ (zetaZeroOrder z - 1) * g s +
          (s - z) ^ zetaZeroOrder z * _root_.deriv g s := by
    rw [hs_eq.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => (w - z) ^ zetaZeroOrder z)
        ((zetaZeroOrder z : ℂ) * (s - z) ^ (zetaZeroOrder z - 1)) s := by
      have hlin : HasDerivAt (fun w : ℂ => w - z) 1 s := (hasDerivAt_id s).sub_const z
      simpa using hlin.fun_pow (zetaZeroOrder z)
    have hd2 : HasDerivAt g (_root_.deriv g s) s := hs_an.differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ => (w - z) ^ zetaZeroOrder z * g w)
        ((zetaZeroOrder z : ℂ) * (s - z) ^ (zetaZeroOrder z - 1) * g s +
          (s - z) ^ zetaZeroOrder z * _root_.deriv g s) s := hd1.mul hd2
    exact hmul.deriv
  rw [hderiv, hval]
  cases hn : zetaZeroOrder z with
  | zero =>
    simp
  | succ m =>
    have hpow_ne : (s - z) ^ (m + 1) ≠ 0 := pow_ne_zero _ hs_sub
    have hpow_succ : (s - z) ^ (m + 1) = (s - z) ^ m * (s - z) := pow_succ (s - z) m
    rw [Nat.add_sub_cancel, hpow_succ]
    have hm_ne : (s - z) ^ m ≠ 0 := pow_ne_zero _ hs_sub
    field_simp [hm_ne, hs_sub, hs_gne]
    ring

/-- **Multiplicity-Weighted Finite Zero Spectral Sum (`∑_{ρ ∈ Z} ord_ρ(ζ) * f̂((ρ - 1/2)/i)`):** -/
noncomputable def finiteZeroSpectralSumWithMult (f : ℝ → ℂ) (Z : Finset ℂ) : ℂ :=
  ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * loopMellinFourierTransform f (criticalStripToSpectral ρ)

/-- **Box-Interior Principal-Part Remainder for `deriv zetaMulSubOne / zetaMulSubOne`:**
Subtracts `∑_{ρ ∈ Z(box)} ord_ρ(ζ) / (s - ρ)` and fills in each removable pole at `ρ ∈ Z(box)`
via `limUnder (𝓝[≠] ρ)`. -/
noncomputable def boxLogDerivRemainder (box : GuinandWeilBox) (s : ℂ) : ℂ :=
  let Z := (canonicalBoxEnclosedZeroSet box).zeros
  let R₀ : ℂ → ℂ := fun w =>
    _root_.deriv zetaMulSubOne w / zetaMulSubOne w -
      ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹
  if s ∈ Z then limUnder (𝓝[≠] s) R₀ else R₀ s

/-- **Unconditional Differentiability of `boxLogDerivRemainder box` on `box.closedRect`:**
Whenever `box.σ₀ = 1` and `riemannZeta` has no zeros on the top horizontal boundary
`[-1/2, 3/2] × {box.T}`, `boxLogDerivRemainder box` is complex-differentiable at EVERY
point of `box.closedRect`. -/
theorem differentiableOn_boxLogDerivRemainder
    (box : GuinandWeilBox) (hσ : box.σ₀ = 1)
    (hno_top : ∀ x : ℝ, x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      riemannZeta ((x : ℂ) + (box.T : ℝ) * Complex.I) ≠ 0) :
    DifferentiableOn ℂ (boxLogDerivRemainder box) box.closedRect := by
  let Z := (canonicalBoxEnclosedZeroSet box).zeros
  let R₀ : ℂ → ℂ := fun w =>
    _root_.deriv zetaMulSubOne w / zetaMulSubOne w -
      ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹
  have hleft_eq : box.leftRe = -1 / 2 := by unfold GuinandWeilBox.leftRe; rw [hσ]; norm_num
  have hright_eq : box.rightRe = 3 / 2 := by unfold GuinandWeilBox.rightRe; rw [hσ]; norm_num
  -- Every zero of `zetaMulSubOne` in `box.closedRect` belongs to `Z`
  have hzero_in_Z : ∀ s ∈ box.closedRect, zetaMulSubOne s = 0 → s ∈ Z := by
    intro s hs hzs
    have hre_lo : -1 / 2 ≤ s.re := by simpa [GuinandWeilBox.closedRect, hleft_eq] using hs.1.1
    have hre_hi : s.re ≤ 3 / 2 := by simpa [GuinandWeilBox.closedRect, hright_eq] using hs.1.2
    have him_lo : -box.T ≤ s.im := hs.2.1
    have him_hi : s.im ≤ box.T := hs.2.2
    have h0 : 0 < s.re := by
      by_contra hle
      exact zetaMulSubOne_ne_zero_of_neg_one_lt_re_le_zero (by linarith) (not_lt.mp hle) hzs
    have h1 : s.re < 1 := by
      by_contra hge
      exact zetaMulSubOne_ne_zero_of_one_le_re (not_lt.mp hge) hzs
    have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hz_zeta : riemannZeta s = 0 := by
      rw [zetaMulSubOne_of_ne_one hs1] at hzs
      exact (mul_eq_zero.mp hzs).resolve_left (sub_ne_zero.mpr hs1)
    have him_lt : s.im < box.T := by
      rcases lt_or_eq_of_le him_hi with hlt | heq
      · exact hlt
      · exfalso
        have hs_eq : s = (s.re : ℂ) + (box.T : ℝ) * Complex.I := by
          apply Complex.ext <;> simp [heq]
        rw [hs_eq] at hz_zeta
        exact hno_top s.re ⟨hre_lo, hre_hi⟩ hz_zeta
    have him_gt : -box.T < s.im := by
      rcases lt_or_eq_of_le him_lo with hlt | heq
      · exact hlt
      · exfalso
        have hs_conj : starRingEnd ℂ s = (s.re : ℂ) + (box.T : ℝ) * Complex.I := by
          apply Complex.ext
          · simp
          · simp [← heq]
        have hz_conj : riemannZeta (starRingEnd ℂ s) = 0 := by
          rw [riemannZeta_conj hs1, hz_zeta, map_zero]
        rw [hs_conj] at hz_conj
        exact hno_top s.re ⟨hre_lo, hre_hi⟩ hz_conj
    change s ∈ (canonicalBoxEnclosedZeroSet box).zeros
    rw [mem_canonicalBoxEnclosedZeroSet_iff]
    exact ⟨⟨by linarith, by linarith, him_gt, him_lt⟩, h0, h1, hz_zeta⟩
  intro s hs
  by_cases hsZ : s ∈ Z
  · -- Removable pole case: `s ∈ Z`, agrees on `𝓝 s` with an analytic function
    obtain ⟨H, hH_an, hH_ev⟩ := exists_analyticAt_logDeriv_zetaMulSubOne_sub_pole s
    let G : ℂ → ℂ := fun w => H w - ∑ ρ ∈ Z.erase s, (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹
    have hG_an : AnalyticAt ℂ G s := by
      refine hH_an.sub ?_
      have hsum_an : AnalyticAt ℂ
          (fun w : ℂ => ∑ ρ ∈ Z.erase s, (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹) s := by
        refine Finset.analyticAt_fun_sum (Z.erase s) fun ρ hρ => ?_
        have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ).symm
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hsρ)
      exact hsum_an
    have hR0_ev : ∀ᶠ w in 𝓝[≠] s, R₀ w = G w := by
      filter_upwards [hH_ev] with w hw
      dsimp only [R₀, G]
      rw [← Finset.add_sum_erase Z (fun ρ => (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹) hsZ]
      linear_combination hw
    have hlim_G : Tendsto R₀ (𝓝[≠] s) (𝓝 (G s)) :=
      (hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hR0_ev.mono fun _ h => h.symm)
    have hlim_eq : limUnder (𝓝[≠] s) R₀ = G s := hlim_G.limUnder_eq
    have hrem_ev : boxLogDerivRemainder box =ᶠ[𝓝 s] G := by
      have hZ_avoid : ∀ᶠ w in 𝓝 s, w ∉ Z.erase s := by
        have hopen : IsOpen ((↑(Z.erase s) : Set ℂ)ᶜ) := (Z.erase s).finite_toSet.isClosed.isOpen_compl
        exact hopen.mem_nhds (by simp)
      have hR0_nhds : ∀ᶠ w in 𝓝 s, w ≠ s → R₀ w = G w :=
        eventually_nhdsWithin_iff.mp hR0_ev
      filter_upwards [hZ_avoid, hR0_nhds] with w hw_ne_erase hw_eq
      unfold boxLogDerivRemainder
      dsimp only
      by_cases hws : w = s
      · subst hws
        have hsZ' : w ∈ (canonicalBoxEnclosedZeroSet box).zeros := hsZ
        simp only [hsZ', ↓reduceIte]
        exact hlim_eq
      · have hw_not_Z : w ∉ (canonicalBoxEnclosedZeroSet box).zeros :=
          fun hwZ => hw_ne_erase (Finset.mem_erase.mpr ⟨hws, hwZ⟩)
        simp only [hw_not_Z, ↓reduceIte]
        exact hw_eq hws
    exact (hG_an.differentiableAt.congr_of_eventuallyEq hrem_ev).differentiableWithinAt
  · -- Regular point case: `s ∉ Z`, so `zetaMulSubOne s ≠ 0` and `R₀` is analytic at `s`
    have hzs_ne : zetaMulSubOne s ≠ 0 := fun h0 => hsZ (hzero_in_Z s hs h0)
    have hR0_an : AnalyticAt ℂ R₀ s := by
      have ha1 := analyticOnNhd_zetaMulSubOne s (mem_univ s)
      have h1 : AnalyticAt ℂ (fun w => _root_.deriv zetaMulSubOne w / zetaMulSubOne w) s :=
        ha1.deriv.div ha1 hzs_ne
      have h2 : AnalyticAt ℂ (fun w => ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (w - ρ)⁻¹) s := by
        refine Finset.analyticAt_fun_sum Z fun ρ hρ => ?_
        have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr fun h => hsZ (h ▸ hρ)
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hsρ)
      exact h1.sub h2
    have hrem_ev : boxLogDerivRemainder box =ᶠ[𝓝 s] R₀ := by
      have hopen : IsOpen ((↑Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds (by simpa using hsZ)] with w hw
      have hwZ : w ∉ (canonicalBoxEnclosedZeroSet box).zeros := by simpa [Z] using hw
      unfold boxLogDerivRemainder
      simp only [hwZ, ↓reduceIte, R₀, Z]
    exact (hR0_an.differentiableAt.congr_of_eventuallyEq hrem_ev).differentiableWithinAt

/-- **100% Unconditional Rectangular Cauchy Residue Formula for `weilZetaContourIntegrand`:**
For EVERY width-1 `GuinandWeilBox` (`box.σ₀ = 1`) whose top horizontal edge avoids zeros of
`riemannZeta` and EVERY `pw : PaleyWienerTestFunction`,
`(2πi)⁻¹ ∮_{∂box} (ζ'/ζ)(s) * f̂((s - 1/2)/i) ds =
  ∑_{ρ ∈ Z(box)} ord_ρ(ζ) * f̂((ρ - 1/2)/i) - f̂(-I/2)`.
Discharges `h_rect_residue` unconditionally with exact analytic zero multiplicities! -/
theorem guinandWeilRectIntegral_weilZeta_unconditional
    (box : GuinandWeilBox) (hσ : box.σ₀ = 1)
    (hno_top : ∀ x : ℝ, x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      riemannZeta ((x : ℂ) + (box.T : ℝ) * Complex.I) ≠ 0)
    (pw : PaleyWienerTestFunction) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
      finiteZeroSpectralSumWithMult pw.f (canonicalBoxEnclosedZeroSet box).zeros -
        loopMellinFourierTransform pw.f (-Complex.I / 2) := by
  classical
  let Z := (canonicalBoxEnclosedZeroSet box).zeros
  let Φ : ℂ → ℂ := fun s => loopMellinFourierTransform pw.f (criticalStripToSpectral s)
  have hΦ_diff : Differentiable ℂ Φ :=
    (differentiable_loopMellinFourierTransform pw).comp
      ((differentiable_id.sub (differentiable_const (1 / 2 : ℂ))).div_const Complex.I)
  have h1_int : box.memInterior (1 : ℂ) := by
    unfold GuinandWeilBox.memInterior GuinandWeilBox.leftRe GuinandWeilBox.rightRe
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [box.hσ₀, box.hT]
  have h1_not_Z : (1 : ℂ) ∉ Z := by
    intro h1
    have hstrip := (canonicalBoxEnclosedZeroSet box).in_critical_strip 1 h1
    simp at hstrip
  have hZ_int : ∀ ρ ∈ Z, box.memInterior ρ := fun ρ hρ =>
    (canonicalBoxEnclosedZeroSet box).mem_interior ρ hρ
  let Z' : Finset ℂ := insert (1 : ℂ) Z
  let c : ℂ → ℂ := fun w =>
    if w = 1 then -Φ 1 else (zetaZeroOrder w : ℂ) * Φ w
  have hZ'_int : ∀ w ∈ Z', box.memInterior w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · exact h1_int
    · exact hZ_int w hmem
  -- Holomorphic remainder `h` on `box.closedRect` via `dslope Φ w`
  let h : ℂ → ℂ := fun s =>
    (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * dslope Φ ρ s) - dslope Φ 1 s +
      boxLogDerivRemainder box s * Φ s
  have hdslope_diff : ∀ w : ℂ, Differentiable ℂ (dslope Φ w) := fun w => by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hΦ_diff.differentiableOn
  have hh_diff : DifferentiableOn ℂ h box.closedRect := by
    have h1 : DifferentiableOn ℂ (fun s => ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * dslope Φ ρ s)
        box.closedRect := by
      refine DifferentiableOn.fun_sum fun ρ _ => ?_
      exact (differentiableOn_const _).mul (hdslope_diff ρ).differentiableOn
    have h2 : DifferentiableOn ℂ (dslope Φ 1) box.closedRect :=
      (hdslope_diff 1).differentiableOn
    have h3 : DifferentiableOn ℂ (fun s => boxLogDerivRemainder box s * Φ s) box.closedRect :=
      (differentiableOn_boxLogDerivRemainder box hσ hno_top).mul hΦ_diff.differentiableOn
    exact (h1.sub h2).add h3
  have hleft_eq : box.leftRe = -1 / 2 := by unfold GuinandWeilBox.leftRe; rw [hσ]; norm_num
  have hright_eq : box.rightRe = 3 / 2 := by unfold GuinandWeilBox.rightRe; rw [hσ]; norm_num
  have hdecomp : ∀ s : ℂ, box.memBoundary s →
      weilZetaContourIntegrand pw s = (∑ w ∈ Z', c w * (s - w)⁻¹) + h s := by
    intro s hs
    have hs1 : s ≠ 1 := box.ne_of_memInterior_memBoundary h1_int hs
    have hs_not_Z : s ∉ (canonicalBoxEnclosedZeroSet box).zeros := fun hsZ =>
      box.ne_of_memInterior_memBoundary (hZ_int s hsZ) hs rfl
    have hs_zeta_ne : riemannZeta s ≠ 0 := by
      rcases hs with ⟨hx, hy | hy⟩ | ⟨hx | hx, _⟩
      · have hx' : s.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
          simpa [hleft_eq, hright_eq] using hx
        have hs_conj : starRingEnd ℂ s = (s.re : ℂ) + (box.T : ℝ) * Complex.I := by
          apply Complex.ext
          · simp
          · simp [hy]
        intro hz0
        have hz_conj : riemannZeta (starRingEnd ℂ s) = 0 := by
          rw [riemannZeta_conj hs1, hz0, map_zero]
        rw [hs_conj] at hz_conj
        exact hno_top s.re hx' hz_conj
      · have hx' : s.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
          simpa [hleft_eq, hright_eq] using hx
        have hs_eq : s = (s.re : ℂ) + (box.T : ℝ) * Complex.I := by
          apply Complex.ext <;> simp [hy]
        rw [hs_eq]
        exact hno_top s.re hx'
      · have hre : s.re = -1 / 2 := by rw [hx, hleft_eq]
        intro hz0
        have hgz : zetaMulSubOne s = 0 := by rw [zetaMulSubOne_of_ne_one hs1, hz0, mul_zero]
        exact zetaMulSubOne_ne_zero_of_neg_one_lt_re_le_zero (by linarith) (by linarith) hgz
      · have hre : s.re = 3 / 2 := by rw [hx, hright_eq]
        exact riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hlog := zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne hs1 hs_zeta_ne
    have hrem_s :
        boxLogDerivRemainder box s =
          _root_.deriv zetaMulSubOne s / zetaMulSubOne s -
            ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (s - ρ)⁻¹ := by
      unfold boxLogDerivRemainder
      simp only [hs_not_Z, ↓reduceIte, Z]
    have hzeta_split :
        zetaLogDeriv s =
          (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (s - ρ)⁻¹) - (s - 1)⁻¹ +
            boxLogDerivRemainder box s := by
      linear_combination hlog - hrem_s
    have hdslope_id : ∀ w : ℂ, s ≠ w →
        (s - w)⁻¹ * Φ s = Φ w * (s - w)⁻¹ + dslope Φ w s := by
      intro w hsw
      have hsw' : s - w ≠ 0 := sub_ne_zero.mpr hsw
      rw [dslope_of_ne _ hsw, slope_def_field]
      field_simp [hsw']
      ring
    unfold weilZetaContourIntegrand
    change zetaLogDeriv s * Φ s = _
    rw [hzeta_split, add_mul, sub_mul, Finset.sum_mul]
    have hsum_terms :
        ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * (s - ρ)⁻¹ * Φ s =
        (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * Φ ρ * (s - ρ)⁻¹) +
          ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * dslope Φ ρ s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hsρ : s ≠ ρ := box.ne_of_memInterior_memBoundary (hZ_int ρ hρ) hs
      rw [mul_assoc, hdslope_id ρ hsρ]
      ring
    rw [hsum_terms, hdslope_id 1 hs1]
    rw [Finset.sum_insert h1_not_Z]
    have hsum_Z' :
        ∑ w ∈ Z, c w * (s - w)⁻¹ =
        ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) * Φ ρ * (s - ρ)⁻¹ := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρ1 : ρ ≠ 1 := fun h1 => h1_not_Z (h1 ▸ hρ)
      simp [c, hρ1]
    rw [hsum_Z']
    dsimp only [c, h]
    simp only [↓reduceIte]
    ring
  rw [guinandWeilRectIntegral_meromorphic_simple_poles box Z' c hZ'_int hh_diff hdecomp,
      Finset.sum_insert h1_not_Z]
  have hsum_c :
      ∑ w ∈ Z, c w = finiteZeroSpectralSumWithMult pw.f Z := by
    unfold finiteZeroSpectralSumWithMult
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ1 : ρ ≠ 1 := fun h1 => h1_not_Z (h1 ▸ hρ)
    simp [c, hρ1, Φ]
  have hPhi1 : Φ 1 = loopMellinFourierTransform pw.f (-Complex.I / 2) := by
    dsimp only [Φ]
    congr 1
    unfold criticalStripToSpectral
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hsum_c]
  simp only [c, ↓reduceIte, hPhi1]
  ring

end GeometricSingularityLoop
