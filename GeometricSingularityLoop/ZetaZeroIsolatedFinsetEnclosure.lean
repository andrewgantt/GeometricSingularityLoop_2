module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import GeometricSingularityLoop.ExactGuinandWeilArchimedeanClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Entire Pole-Cleared Riemann Zeta Function (`g(s) = (s - 1) * ζ(s)` with `g(1) = 1`):**
Removes the simple pole of `riemannZeta` at `s = 1` via `Function.update`. -/
noncomputable def zetaMulSubOne : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

/-- **Value of `zetaMulSubOne` at `s = 1` (`zetaMulSubOne 1 = 1`):** -/
@[simp] theorem zetaMulSubOne_one : zetaMulSubOne 1 = 1 :=
  Function.update_self 1 1 (fun s : ℂ => (s - 1) * riemannZeta s)

/-- **Value of `zetaMulSubOne` Away From `s = 1` (`(s - 1) * riemannZeta s`):** -/
theorem zetaMulSubOne_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs 1 (fun w : ℂ => (w - 1) * riemannZeta w)

/-- **Unconditional Entirety of `zetaMulSubOne` (`Differentiable ℂ zetaMulSubOne`):**
Follows from `differentiableAt_riemannZeta` on `{1}ᶜ`, `riemannZeta_residue_one`, and
Riemann's removable singularity theorem (`Complex.differentiableOn_compl_singleton_and_continuousAt_iff`). -/
theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ))
    univ_mem).mp ⟨?_, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by simpa using hs
    have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hev : zetaMulSubOne =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [hopen.mem_nhds hs1] with w hw
      exact zetaMulSubOne_of_ne_one hw
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul
        (differentiableAt_riemannZeta hs1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  · rw [ContinuousAt, zetaMulSubOne_one]
    have hres : Tendsto zetaMulSubOne (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (zetaMulSubOne_of_ne_one hw).symm
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hres_ev := (Metric.tendsto_nhds.mp hres) ε hε
    rw [eventually_nhdsWithin_iff] at hres_ev
    filter_upwards [hres_ev] with w hw
    by_cases h1 : w = 1
    · subst h1; simpa [zetaMulSubOne_one] using hε
    · exact hw h1

/-- **Global Analyticity of `zetaMulSubOne` on `ℂ`:** -/
theorem analyticOnNhd_zetaMulSubOne : AnalyticOnNhd ℂ zetaMulSubOne univ :=
  differentiable_zetaMulSubOne.differentiableOn.analyticOnNhd isOpen_univ

/-- **Exact Simple-Pole Principal-Part Identity for `ζ'/ζ` at `s = 1`:**
For every `s ≠ 1` with `riemannZeta s ≠ 0`,
`zetaLogDeriv s + (s - 1)⁻¹ = deriv zetaMulSubOne s / zetaMulSubOne s`,
whose right-hand side is analytic in a neighborhood of `s = 1`. -/
theorem zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne
    {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    zetaLogDeriv s + (s - 1)⁻¹ = deriv zetaMulSubOne s / zetaMulSubOne s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hev : zetaMulSubOne =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds hs1] with w hw
    exact zetaMulSubOne_of_ne_one hw
  have hderiv : deriv zetaMulSubOne s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := hd1.mul hd2
    simpa using hmul.deriv
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [hderiv, zetaMulSubOne_of_ne_one hs1]
  unfold zetaLogDeriv
  field_simp [hs_sub, hz]
  ring

/-- **Analyticity of the Pole-Cleared Logarithmic Derivative `deriv zetaMulSubOne / zetaMulSubOne` at `s = 1`:** -/
theorem analyticAt_logDeriv_zetaMulSubOne_one :
    AnalyticAt ℂ (fun s : ℂ => deriv zetaMulSubOne s / zetaMulSubOne s) 1 := by
  have ha : AnalyticAt ℂ zetaMulSubOne 1 := analyticOnNhd_zetaMulSubOne 1 (mem_univ 1)
  exact ha.deriv.div ha (by simp)

/-- **Isolation of Every Zero of `zetaMulSubOne` (and Hence Every Zero of `riemannZeta`):**
Since `zetaMulSubOne` is entire and `zetaMulSubOne 1 = 1 ≠ 0`, `zetaMulSubOne` is
eventually non-zero in the punctured neighborhood `𝓝[≠] z` of every point `z : ℂ`. -/
theorem zetaMulSubOne_eventually_ne_zero (z : ℂ) :
    ∀ᶠ w : ℂ in 𝓝[≠] z, zetaMulSubOne w ≠ 0 := by
  rcases (analyticOnNhd_zetaMulSubOne z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero
    with hzero | hne
  · exfalso
    have h1 := analyticOnNhd_zetaMulSubOne.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hzero (mem_univ (1 : ℂ))
    simp at h1
  · exact hne

/-- **Finiteness of Zeros of `zetaMulSubOne` Inside Any Compact Set `K ⊆ ℂ`:** -/
theorem finite_zetaMulSubOne_zeros_in_compact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z : ℂ | zetaMulSubOne z = 0}).Finite := by
  have hcover : ∀ z ∈ K, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ≠ z → zetaMulSubOne w ≠ 0 := by
    intro z _
    have hev := zetaMulSubOne_eventually_ne_zero z
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
    rcases hev with ⟨U, hU_prop, hU_open, hzU⟩
    exact ⟨U, hU_open, hzU, fun w hw hne => hU_prop w hw hne⟩
  choose U hU_open hzU hU_iso using fun z : ℂ =>
    (by
      have hev := zetaMulSubOne_eventually_ne_zero z
      rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
      rcases hev with ⟨V, hV_prop, hV_open, hzV⟩
      exact ⟨V, hV_open, hzV, fun w hw hne => hV_prop w hw hne⟩ :
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, w ≠ z → zetaMulSubOne w ≠ 0)
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover U hU_open (fun z _ => mem_iUnion.mpr ⟨z, hzU z⟩)
  refine t.finite_toSet.subset fun w hw => ?_
  have hw_cov := ht_cover hw.1
  rw [mem_iUnion₂] at hw_cov
  rcases hw_cov with ⟨z, hz_t, hw_Uz⟩
  by_cases hwz : w = z
  · exact hwz ▸ hz_t
  · exfalso
    exact hU_iso z w hw_Uz hwz hw.2

/-- **Finiteness of Non-Pole Zeros of `riemannZeta` Inside Any Compact Set `K ⊆ ℂ`:** -/
theorem finite_zeta_zeros_in_compact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z : ℂ | z ≠ 1 ∧ riemannZeta z = 0}).Finite := by
  refine (finite_zetaMulSubOne_zeros_in_compact hK).subset fun z hz => ?_
  refine ⟨hz.1, ?_⟩
  change zetaMulSubOne z = 0
  rw [zetaMulSubOne_of_ne_one hz.2.1, hz.2.2, mul_zero]

/-- **Compact Closed Rectangle Covering Every `GuinandWeilBox`:** -/
def GuinandWeilBox.compactClosedRect (box : GuinandWeilBox) : Set ℂ :=
  {s : ℂ | box.leftRe ≤ s.re ∧ s.re ≤ box.rightRe ∧ -box.T ≤ s.im ∧ s.im ≤ box.T}

/-- **Compactness of `box.compactClosedRect`:** -/
theorem GuinandWeilBox.isCompact_compactClosedRect (box : GuinandWeilBox) :
    IsCompact box.compactClosedRect := by
  have heq : box.compactClosedRect =
      Complex.equivRealProdCLM.toHomeomorph.symm ''
        (Icc box.leftRe box.rightRe ×ˢ Icc (-box.T) box.T) := by
    ext s
    constructor
    · intro hs
      refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, ⟨hs.2.2.1, hs.2.2.2⟩⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
      exact ⟨by simpa using hx1, by simpa using hx2, by simpa using hy1, by simpa using hy2⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous

/-- **Finiteness of Critical-Strip Zeros of `riemannZeta` in the Interior of Any `GuinandWeilBox`:** -/
theorem finite_criticalStrip_zeros_in_box (box : GuinandWeilBox) :
    {ρ : ℂ | box.InInterior ρ ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0}.Finite := by
  refine (finite_zeta_zeros_in_compact box.isCompact_compactClosedRect).subset fun ρ hρ => ?_
  refine ⟨⟨le_of_lt hρ.1.1, le_of_lt hρ.1.2.1, le_of_lt hρ.1.2.2.1, le_of_lt hρ.1.2.2.2⟩, ?_, hρ.2.2.2⟩
  intro h1
  have := congrArg Complex.re h1
  simp at this
  linarith [hρ.2.2.1]

/-- **Unconditional Canonical `BoxEnclosedZeroSet` Constructor for EVERY `GuinandWeilBox`:**
Collects all critical-strip zeros of `riemannZeta` lying inside `box.InInterior` as a
genuine `Finset ℂ` via `finite_criticalStrip_zeros_in_box`, permanently discharging the
`zeroSet` existence hypothesis of `ExactGuinandWeilBridge`! -/
noncomputable def canonicalBoxEnclosedZeroSet (box : GuinandWeilBox) : BoxEnclosedZeroSet box where
  zeros := (finite_criticalStrip_zeros_in_box box).toFinset
  mem_interior := fun ρ hρ => by
    have h := (finite_criticalStrip_zeros_in_box box).mem_toFinset.mp hρ
    exact h.1
  in_critical_strip := fun ρ hρ => by
    have h := (finite_criticalStrip_zeros_in_box box).mem_toFinset.mp hρ
    exact ⟨h.2.1, h.2.2.1⟩
  is_zeta_zero := fun ρ hρ => by
    have h := (finite_criticalStrip_zeros_in_box box).mem_toFinset.mp hρ
    exact h.2.2.2

/-- **Exact Membership Characterization for `canonicalBoxEnclosedZeroSet box`:** -/
theorem mem_canonicalBoxEnclosedZeroSet_iff (box : GuinandWeilBox) (ρ : ℂ) :
    ρ ∈ (canonicalBoxEnclosedZeroSet box).zeros ↔
      box.InInterior ρ ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 :=
  (finite_criticalStrip_zeros_in_box box).mem_toFinset

/-- **Unconditional Eventual Enclosure of EVERY Critical-Strip Zero Along Any Divergent Box Sequence:**
Permanently discharges `ExactOffLineDomination.eventually_enclosed`! -/
theorem eventually_mem_canonicalBoxEnclosedZeroSet
    (box : ℕ → GuinandWeilBox) (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ∀ᶠ k : ℕ in atTop, ρ ∈ (canonicalBoxEnclosedZeroSet (box k)).zeros := by
  have hT_gt : ∀ᶠ k : ℕ in atTop, |ρ.im| < (box k).T :=
    hT_lim.eventually (eventually_gt_atTop |ρ.im|)
  filter_upwards [hT_gt] with k hkT
  rw [mem_canonicalBoxEnclosedZeroSet_iff]
  have hσ := (box k).hσ₀
  have hleft : (box k).leftRe < ρ.re := by
    unfold GuinandWeilBox.leftRe; linarith
  have hright : ρ.re < (box k).rightRe := by
    unfold GuinandWeilBox.rightRe; linarith
  have him := abs_lt.mp hkT
  exact ⟨⟨hleft, hright, him.1, him.2⟩, h0, h1, hz⟩

/-- **Ultra-Minimal 2-Field Guinand–Weil Bridge (Modules 112–131):**
Permanently discharges `zeroSet` (via `canonicalBoxEnclosedZeroSet`) in addition to ALL
Archimedean, prime-orbit, horizontal, pole, width, and reflection terms!
Only TWO analytic zeta-side fields remain:
1. `hadamard : HadamardLocalPartialFractionCert 1`,
2. `h_rect_residue` (simple-pole Cauchy residue identity along `canonicalBoxEnclosedZeroSet`). -/
structure TwoFieldGuinandWeilBridge where
  hadamard : HadamardLocalPartialFractionCert 1
  h_rect_residue :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral (pigeonholeBoxSeq hadamard k) (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f
            (canonicalBoxEnclosedZeroSet (pigeonholeBoxSeq hadamard k)).zeros -
          loopMellinFourierTransform pw.f (-Complex.I / 2)

/-- **Canonical Promotion `TwoFieldGuinandWeilBridge → ExactGuinandWeilBridge`:** -/
noncomputable def TwoFieldGuinandWeilBridge.toExactGuinandWeilBridge
    (b : TwoFieldGuinandWeilBridge) : ExactGuinandWeilBridge where
  hadamard := b.hadamard
  zeroSet := fun k => canonicalBoxEnclosedZeroSet (pigeonholeBoxSeq b.hadamard k)
  h_rect_residue := b.h_rect_residue

/-- **Master Explicit Formula Convergence Directly From the 2-Field `TwoFieldGuinandWeilBridge`:** -/
theorem TwoFieldGuinandWeilBridge.tendsto_explicit_formula
    (b : TwoFieldGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        finiteZeroSpectralSum pw.f
          (canonicalBoxEnclosedZeroSet (pigeonholeBoxSeq b.hadamard k)).zeros)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw)) :=
  b.toExactGuinandWeilBridge.tendsto_explicit_formula pw

/-- **Single-Condition Off-Line Residual Bound (`eventually_enclosed` Permanently Discharged!):** -/
def TwoFieldOffLineResidualBound (b : TwoFieldGuinandWeilBridge) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∀ᶠ k : ℕ in atTop,
        ∑ ρ' ∈ (canonicalBoxEnclosedZeroSet (pigeonholeBoxSeq b.hadamard k)).zeros.erase ρ,
          (loopMellinFourierTransform
            (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
            (criticalStripToSpectral ρ')).re ≤ C

/-- **Top-Level `_root_.RiemannHypothesis` Closure From the 2-Field `TwoFieldGuinandWeilBridge`:**
Derives Mathlib's canonical `_root_.RiemannHypothesis` from the ultra-minimal 2-field
explicit formula bridge together with `ExactPaleyWienerWeilPositivity` and the single-condition
`TwoFieldOffLineResidualBound` (with `zeroSet`, `eventually_enclosed`, and ALL Archimedean /
prime-orbit / horizontal / pole / reflection terms unconditionally discharged!). -/
theorem riemannHypothesis_of_twoFieldGuinandWeilBridge
    (b : TwoFieldGuinandWeilBridge)
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (hRes : TwoFieldOffLineResidualBound b) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_exactGuinandWeilBridge b.toExactGuinandWeilBridge hWeilPos ?_
  refine ⟨?_, ?_⟩
  · intro ρ h0 h1 hz _
    exact eventually_mem_canonicalBoxEnclosedZeroSet
      (pigeonholeBoxSeq b.hadamard) (tendsto_pigeonholeBoxSeq_T b.hadamard) h0 h1 hz
  · exact hRes

end GeometricSingularityLoop
