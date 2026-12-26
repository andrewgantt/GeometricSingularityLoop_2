module

public import Mathlib.Analysis.Complex.AbsMax
public import GeometricSingularityLoop.BorelCaratheodoryBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Disk Blaschke Factor Centered at `c` of Radius `R` for a Zero `ρ`:**
`b_{c, R, ρ}(z) = R * (z - ρ) / (R² - conj(ρ - c) * (z - c))`. -/
noncomputable def blaschkeFactor (c : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  ((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))

/-- **Denominator Lower Bound and Non-Vanishing for `blaschkeFactor` on `Metric.closedBall c R`:** -/
theorem blaschkeFactor_den_norm_ge
    {c ρ z : ℂ} {R : ℝ} (hρ : ‖ρ - c‖ < R) (hz : ‖z - c‖ ≤ R) :
    R ^ 2 - ‖ρ - c‖ * ‖z - c‖ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ ∧
      (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c) ≠ 0 := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hρ
  have hpos : 0 < R ^ 2 - ‖ρ - c‖ * ‖z - c‖ := by
    have hmul : ‖ρ - c‖ * ‖z - c‖ < R * R :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hρ hz (norm_nonneg _) hR_pos
    nlinarith
  have hR2 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hprod : ‖starRingEnd ℂ (ρ - c) * (z - c)‖ = ‖ρ - c‖ * ‖z - c‖ := by
    rw [norm_mul, Complex.norm_conj]
  have htri : ‖(R : ℂ) ^ 2‖ ≤
      ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ + ‖starRingEnd ℂ (ρ - c) * (z - c)‖ := by
    calc ‖(R : ℂ) ^ 2‖
        = ‖((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) +
            starRingEnd ℂ (ρ - c) * (z - c)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hge : R ^ 2 - ‖ρ - c‖ * ‖z - c‖ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ := by
    linarith
  refine ⟨hge, ?_⟩
  intro h0
  rw [h0, norm_zero] at hge
  linarith

/-- **Unimodularity of `blaschkeFactor` on the Boundary Circle `Metric.sphere c R`:** -/
theorem norm_blaschkeFactor_sphere_eq_one
    {c ρ z : ℂ} {R : ℝ} (hρ : ‖ρ - c‖ < R) (hz : z ∈ Metric.sphere c R) :
    ‖blaschkeFactor c R ρ z‖ = 1 := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hρ
  have hz_eq : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  set u : ℂ := z - c
  set a : ℂ := ρ - c
  have hu_norm : ‖u‖ = R := hz_eq
  have hu_mul : u * starRingEnd ℂ u = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu_norm]
    push_cast
    rfl
  have hden_eq : (R : ℂ) ^ 2 - starRingEnd ℂ a * u = u * starRingEnd ℂ (u - a) := by
    calc (R : ℂ) ^ 2 - starRingEnd ℂ a * u
        = u * starRingEnd ℂ u - starRingEnd ℂ a * u := by rw [← hu_mul]
      _ = u * (starRingEnd ℂ u - starRingEnd ℂ a) := by ring
      _ = u * starRingEnd ℂ (u - a) := by rw [← map_sub]
  have hnum_eq : (R : ℂ) * (z - ρ) = (R : ℂ) * (u - a) := by
    dsimp [u, a]; ring
  have hua_ne : u - a ≠ 0 := by
    intro h0
    have heq : u = a := sub_eq_zero.mp h0
    have : ‖u‖ = ‖a‖ := congrArg norm heq
    rw [hu_norm] at this
    linarith
  unfold blaschkeFactor
  rw [show (R : ℂ) * (z - ρ) = (R : ℂ) * (u - a) from hnum_eq,
      show (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c) = u * starRingEnd ℂ (u - a) from hden_eq,
      norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      hu_norm, Complex.norm_conj]
  exact div_self (mul_ne_zero hR_pos.ne' (norm_ne_zero_iff.mpr hua_ne))

/-- **Center Modulus of `blaschkeFactor` (`‖b_{c, R, ρ}(c)‖ = ‖ρ - c‖ / R`):** -/
theorem norm_blaschkeFactor_center {c ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor c R ρ c‖ = ‖ρ - c‖ / R := by
  unfold blaschkeFactor
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [show c - ρ = -(ρ - c) by ring, norm_neg]
  field_simp [hR.ne']

/-- **Holomorphicity of `blaschkeFactor c R ρ` on `Metric.closedBall c R`:** -/
theorem analyticAt_blaschkeFactor {c ρ z : ℂ} {R : ℝ}
    (hρ : ‖ρ - c‖ < R) (hz : ‖z - c‖ ≤ R) :
    AnalyticAt ℂ (blaschkeFactor c R ρ) z := by
  have hden := (blaschkeFactor_den_norm_ge hρ hz).2
  have hnum : AnalyticAt ℂ (fun w => (R : ℂ) * (w - ρ)) z :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hden_an : AnalyticAt ℂ (fun w => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c)) z :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  exact hnum.div hden_an hden

/-- **Exact Logarithmic Derivative of a Single Blaschke Factor:** -/
theorem logDeriv_blaschkeFactor {c ρ z : ℂ} {R : ℝ}
    (hρ : ‖ρ - c‖ < R) (hz : ‖z - c‖ ≤ R) (hzρ : z ≠ ρ) :
    _root_.deriv (blaschkeFactor c R ρ) z / blaschkeFactor c R ρ z =
      (z - ρ)⁻¹ + starRingEnd ℂ (ρ - c) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hρ
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hden_ne := (blaschkeFactor_den_norm_ge hρ hz).2
  have hzρ_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hd_num : HasDerivAt (fun w : ℂ => (R : ℂ) * (w - ρ)) (R : ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const ρ).const_mul (R : ℂ)
  have hd_den : HasDerivAt (fun w : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c))
      (-starRingEnd ℂ (ρ - c)) z := by
    have h1 : HasDerivAt (fun w : ℂ => starRingEnd ℂ (ρ - c) * (w - c)) (starRingEnd ℂ (ρ - c)) z := by
      simpa using ((hasDerivAt_id z).sub_const c).const_mul (starRingEnd ℂ (ρ - c))
    exact h1.const_sub ((R : ℂ) ^ 2)
  have hd_div := hd_num.fun_div hd_den hden_ne
  rw [show blaschkeFactor c R ρ = fun w => (R : ℂ) * (w - ρ) /
      ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c)) from rfl, hd_div.deriv]
  field_simp [hR_ne, hzρ_ne, hden_ne]
  ring

/-- **Finiteness of Zeros of Any Non-Identically-Zero Entire Function in Any Compact Set:** -/
theorem finite_zeros_in_compact_of_entire
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hFc : F c ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z : ℂ | F z = 0}).Finite := by
  have hFan : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hev_ne : ∀ z : ℂ, ∀ᶠ w : ℂ in 𝓝[≠] z, F w ≠ 0 := by
    intro z
    rcases (hFan z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hc0 := hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ z) hzero (mem_univ c)
      exact hFc hc0
    · exact hne
  choose U hU_open hzU hU_iso using fun z : ℂ =>
    (by
      have hev := hev_ne z
      rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
      rcases hev with ⟨V, hV_prop, hV_open, hzV⟩
      exact ⟨V, hV_open, hzV, fun w hw hne => hV_prop w hw hne⟩ :
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, w ≠ z → F w ≠ 0)
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover U hU_open (fun z _ => mem_iUnion.mpr ⟨z, hzU z⟩)
  refine t.finite_toSet.subset fun w hw => ?_
  have hw_cov := ht_cover hw.1
  rw [mem_iUnion₂] at hw_cov
  rcases hw_cov with ⟨z, hz_t, hw_Uz⟩
  by_cases hwz : w = z
  · exact hwz ▸ hz_t
  · exfalso
    exact hU_iso z w hw_Uz hwz hw.2

/-- **Finite Blaschke Product Over a Finset of Zeros With Exact Analytic Multiplicities:** -/
noncomputable def blaschkeProduct (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (Z : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ ρ ∈ Z, (blaschkeFactor c R ρ z) ^ (analyticOrderNatAt F ρ)

/-- **Blaschke Quotient With Removable Singularities Filled at `Z`:** -/
noncomputable def blaschkeQuotient (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (Z : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ Z then limUnder (𝓝[≠] z) (fun w => F w / blaschkeProduct c R F Z w)
  else F z / blaschkeProduct c R F Z z

/-- **Holomorphicity, Inner Non-Vanishing, and Exact Factorization of `blaschkeQuotient`:**
For any entire `F` with `F c ≠ 0`, `0 < R₁ < R`, and `Z` the finite set of zeros of `F` in
`Metric.closedBall c R₁`:
1. `G := blaschkeQuotient c R F Z` is complex-differentiable on `Metric.closedBall c R`,
2. `F z = G z * blaschkeProduct c R F Z z` for ALL `z ∈ Metric.closedBall c R`,
3. `G z ≠ 0` for ALL `z ∈ Metric.closedBall c R₁`! -/
theorem blaschkeQuotient_properties
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hFc : F c ≠ 0)
    {R₁ R : ℝ} (hR₁ : 0 < R₁) (hR₁R : R₁ < R)
    (Z : Finset ℂ)
    (hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c R₁ ∧ F z = 0) :
    let G := blaschkeQuotient c R F Z
    DifferentiableOn ℂ G (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.closedBall c R, F z = G z * blaschkeProduct c R F Z z) ∧
      (∀ z ∈ Metric.closedBall c R₁, G z ≠ 0) := by
  dsimp only
  have hR_pos : 0 < R := lt_trans hR₁ hR₁R
  have hFan : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hZ_lt : ∀ ρ ∈ Z, ‖ρ - c‖ < R := fun ρ hρ => by
    have hle : ‖ρ - c‖ ≤ R₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_iff ρ).mp hρ).1
    linarith
  have hord_ne_top : ∀ z : ℂ, analyticOrderAt F z ≠ ⊤ := fun z => by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    exact hFc (hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hzero (mem_univ c))
  have hB_an : ∀ z ∈ Metric.closedBall c R, AnalyticAt ℂ (blaschkeProduct c R F Z) z := fun z hz => by
    have hz_le : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    unfold blaschkeProduct
    exact Finset.analyticAt_fun_prod Z fun ρ hρ =>
      (analyticAt_blaschkeFactor (hZ_lt ρ hρ) hz_le).pow _
  have hB_ne_of_not_mem : ∀ z ∈ Metric.closedBall c R, z ∉ Z → blaschkeProduct c R F Z z ≠ 0 := by
    intro z hz hzZ
    have hz_le : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    unfold blaschkeProduct
    refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ ?_
    unfold blaschkeFactor
    have hden := (blaschkeFactor_den_norm_ge (hZ_lt ρ hρ) hz_le).2
    have hnum : (R : ℂ) * (z - ρ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
        (sub_ne_zero.mpr fun h => hzZ (h ▸ hρ))
    exact div_ne_zero hnum hden
  -- Local analytic non-vanishing representation at every `ρ ∈ Z`
  have hloc_Z : ∀ ρ ∈ Z, ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧ H ρ ≠ 0 ∧
      blaschkeQuotient c R F Z =ᶠ[𝓝 ρ] H := by
    intro ρ hρ
    have hρ_le : ‖ρ - c‖ ≤ R := le_of_lt (hZ_lt ρ hρ)
    obtain ⟨g, hg_an, hg_ne, hFg⟩ := (hFan ρ (mem_univ ρ)).analyticOrderAt_ne_top.mp (hord_ne_top ρ)
    let n : ℕ := analyticOrderNatAt F ρ
    let q : ℂ → ℂ := fun w =>
      ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c))) ^ n *
        ∏ ρ' ∈ Z.erase ρ, (blaschkeFactor c R ρ' w) ^ (analyticOrderNatAt F ρ')
    have hden_ρ := (blaschkeFactor_den_norm_ge (hZ_lt ρ hρ) hρ_le).2
    have hq_an : AnalyticAt ℂ q ρ := by
      have h1 : AnalyticAt ℂ (fun w => ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c))) ^ n) ρ :=
        (analyticAt_const.div
          (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
          hden_ρ).pow n
      have h2 : AnalyticAt ℂ
          (fun w => ∏ ρ' ∈ Z.erase ρ, (blaschkeFactor c R ρ' w) ^ (analyticOrderNatAt F ρ')) ρ :=
        Finset.analyticAt_fun_prod (Z.erase ρ) fun ρ' hρ' =>
          (analyticAt_blaschkeFactor (hZ_lt ρ' (Finset.mem_of_mem_erase hρ')) hρ_le).pow _
      exact h1.mul h2
    have hq_ne : q ρ ≠ 0 := by
      dsimp only [q]
      refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') hden_ρ)) ?_
      refine Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => pow_ne_zero _ ?_
      unfold blaschkeFactor
      have hden' := (blaschkeFactor_den_norm_ge (hZ_lt ρ' (Finset.mem_of_mem_erase hρ')) hρ_le).2
      have hnum' : (R : ℂ) * (ρ - ρ') ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm)
      exact div_ne_zero hnum' hden'
    have hB_fac : ∀ w : ℂ, blaschkeProduct c R F Z w = (w - ρ) ^ n * q w := fun w => by
      unfold blaschkeProduct
      rw [← Finset.mul_prod_erase Z (fun ρ' => (blaschkeFactor c R ρ' w) ^ (analyticOrderNatAt F ρ')) hρ]
      have h1 : blaschkeFactor c R ρ w ^ n =
          (w - ρ) ^ n * ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (w - c))) ^ n := by
        rw [← mul_pow]
        congr 1
        unfold blaschkeFactor
        ring
      change blaschkeFactor c R ρ w ^ n *
          ∏ ρ' ∈ Z.erase ρ, blaschkeFactor c R ρ' w ^ analyticOrderNatAt F ρ' = _
      rw [h1, mul_assoc]
    let H : ℂ → ℂ := fun w => g w / q w
    have hH_an : AnalyticAt ℂ H ρ := hg_an.div hq_an hq_ne
    have hH_ne : H ρ ≠ 0 := div_ne_zero hg_ne hq_ne
    have hquot_ev : ∀ᶠ w in 𝓝[≠] ρ, F w / blaschkeProduct c R F Z w = H w := by
      have hq_ne_ev : ∀ᶠ w in 𝓝 ρ, q w ≠ 0 := hq_an.continuousAt.eventually_ne hq_ne
      have hFg' : ∀ᶠ w in 𝓝 ρ, F w = (w - ρ) ^ n * g w :=
        hFg.mono fun w hw => by simpa [smul_eq_mul, n] using hw
      have hcomb := (hFg'.and hq_ne_ev).filter_mono (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
      filter_upwards [hcomb, self_mem_nhdsWithin] with w ⟨hFw, hqw⟩ hwρ
      rw [hFw, hB_fac w]
      have hpow_ne : (w - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwρ)
      dsimp only [H]
      field_simp [hpow_ne, hqw]
    have hlim_H : Tendsto (fun w => F w / blaschkeProduct c R F Z w) (𝓝[≠] ρ) (𝓝 (H ρ)) :=
      (hH_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hquot_ev.mono fun _ h => h.symm)
    have hlim_eq : limUnder (𝓝[≠] ρ) (fun w => F w / blaschkeProduct c R F Z w) = H ρ :=
      hlim_H.limUnder_eq
    have hG_ev : blaschkeQuotient c R F Z =ᶠ[𝓝 ρ] H := by
      have hZ_avoid : ∀ᶠ w in 𝓝 ρ, w ∉ Z.erase ρ :=
        ((Z.erase ρ).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
      have hquot_nhds : ∀ᶠ w in 𝓝 ρ, w ≠ ρ → F w / blaschkeProduct c R F Z w = H w :=
        eventually_nhdsWithin_iff.mp hquot_ev
      filter_upwards [hZ_avoid, hquot_nhds] with w hw_ne_erase hw_eq
      unfold blaschkeQuotient
      by_cases hwρ : w = ρ
      · subst hwρ
        simp only [hρ, ↓reduceIte]
        exact hlim_eq
      · have hwZ : w ∉ Z := fun hwZ' => hw_ne_erase (Finset.mem_erase.mpr ⟨hwρ, hwZ'⟩)
        simp only [hwZ, ↓reduceIte]
        exact hw_eq hwρ
    exact ⟨H, hH_an, hH_ne, hG_ev⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `DifferentiableOn ℂ (blaschkeQuotient c R F Z) (Metric.closedBall c R)`
    intro z hz
    by_cases hzZ : z ∈ Z
    · obtain ⟨H, hH_an, _, hG_ev⟩ := hloc_Z z hzZ
      exact (hH_an.differentiableAt.congr_of_eventuallyEq hG_ev).differentiableWithinAt
    · have hB_ne : blaschkeProduct c R F Z z ≠ 0 := hB_ne_of_not_mem z hz hzZ
      have hquot_an : AnalyticAt ℂ (fun w => F w / blaschkeProduct c R F Z w) z :=
        (hFan z (mem_univ z)).div (hB_an z hz) hB_ne
      have hG_ev : blaschkeQuotient c R F Z =ᶠ[𝓝 z] fun w => F w / blaschkeProduct c R F Z w := by
        have hopen : IsOpen ((↑Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
        filter_upwards [hopen.mem_nhds (by simpa using hzZ)] with w hw
        have hwZ : w ∉ Z := by simpa using hw
        unfold blaschkeQuotient
        simp only [hwZ, ↓reduceIte]
      exact (hquot_an.differentiableAt.congr_of_eventuallyEq hG_ev).differentiableWithinAt
  · -- 2. `F z = G z * blaschkeProduct c R F Z z` on `Metric.closedBall c R`
    intro z hz
    by_cases hzZ : z ∈ Z
    · have hFz0 : F z = 0 := ((hZ_iff z).mp hzZ).2
      have hord_pos : 1 ≤ analyticOrderNatAt F z := by
        have hne0 : analyticOrderAt F z ≠ 0 := by
          rw [ne_eq, analyticOrderAt_eq_zero]
          push Not
          exact ⟨hFan z (mem_univ z), hFz0⟩
        have hcast : (analyticOrderNatAt F z : ℕ∞) = analyticOrderAt F z :=
          Nat.cast_analyticOrderNatAt (hord_ne_top z)
        have hnat_ne0 : analyticOrderNatAt F z ≠ 0 := fun h0 => hne0 (by rw [← hcast, h0, Nat.cast_zero])
        exact Nat.one_le_iff_ne_zero.mpr hnat_ne0
      have hBz0 : blaschkeProduct c R F Z z = 0 := by
        unfold blaschkeProduct
        refine Finset.prod_eq_zero hzZ ?_
        have hbf0 : blaschkeFactor c R z z = 0 := by simp [blaschkeFactor]
        rw [hbf0, zero_pow (by omega)]
      rw [hFz0, hBz0, mul_zero]
    · unfold blaschkeQuotient
      simp only [hzZ, ↓reduceIte]
      exact (div_mul_cancel₀ (F z) (hB_ne_of_not_mem z hz hzZ)).symm
  · -- 3. `G z ≠ 0` on `Metric.closedBall c R₁`
    intro z hz
    by_cases hzZ : z ∈ Z
    · obtain ⟨H, _, hH_ne, hG_ev⟩ := hloc_Z z hzZ
      rw [hG_ev.self_of_nhds]
      exact hH_ne
    · have hFz_ne : F z ≠ 0 := fun h0 => hzZ ((hZ_iff z).mpr ⟨hz, h0⟩)
      have hz_R : z ∈ Metric.closedBall c R := Metric.closedBall_subset_closedBall hR₁R.le hz
      unfold blaschkeQuotient
      simp only [hzZ, ↓reduceIte]
      exact div_ne_zero hFz_ne (hB_ne_of_not_mem z hz_R hzZ)

/-- **Maximum Modulus Bound for `blaschkeQuotient` on `Metric.closedBall c R` (`‖G z‖ ≤ M`):** -/
theorem norm_blaschkeQuotient_le
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hFc : F c ≠ 0)
    {R₁ R M : ℝ} (hR₁ : 0 < R₁) (hR₁R : R₁ < R)
    (Z : Finset ℂ)
    (hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c R₁ ∧ F z = 0)
    (hM : ∀ z ∈ Metric.sphere c R, ‖F z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall c R, ‖blaschkeQuotient c R F Z z‖ ≤ M := by
  have hR_pos : 0 < R := lt_trans hR₁ hR₁R
  have hprops := blaschkeQuotient_properties hF hFc hR₁ hR₁R Z hZ_iff
  have hdiff_cl : DiffContOnCl ℂ (blaschkeQuotient c R F Z) (Metric.ball c R) :=
    ⟨hprops.1.mono Metric.ball_subset_closedBall,
      by rw [closure_ball c hR_pos.ne']; exact hprops.1.continuousOn⟩
  have hZ_lt : ∀ ρ ∈ Z, ‖ρ - c‖ < R := fun ρ hρ => by
    have hle : ‖ρ - c‖ ≤ R₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_iff ρ).mp hρ).1
    linarith
  have hfront : ∀ z ∈ frontier (Metric.ball c R), ‖blaschkeQuotient c R F Z z‖ ≤ M := by
    intro z hz
    have hz_sph : z ∈ Metric.sphere c R := by
      have h1 : z ∈ Metric.closedBall c R := by
        rw [← closure_ball c hR_pos.ne']
        exact hz.1
      have h2 : z ∉ Metric.ball c R := by
        simpa [Metric.isOpen_ball.interior_eq] using hz.2
      rw [Metric.mem_sphere]
      rw [Metric.mem_closedBall] at h1
      rw [Metric.mem_ball, not_lt] at h2
      exact le_antisymm h1 h2
    have hz_cl : z ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hz_sph
    have hfac := hprops.2.1 z hz_cl
    have hB_norm : ‖blaschkeProduct c R F Z z‖ = 1 := by
      unfold blaschkeProduct
      rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ => ?_
      rw [norm_pow, norm_blaschkeFactor_sphere_eq_one (hZ_lt ρ hρ) hz_sph, one_pow]
    have hnorm_eq : ‖F z‖ = ‖blaschkeQuotient c R F Z z‖ := by
      have := congrArg norm hfac
      rw [norm_mul, hB_norm, mul_one] at this
      exact this
    rw [← hnorm_eq]
    exact hM z hz_sph
  intro z hz
  have hz_clos : z ∈ closure (Metric.ball c R) := by
    rwa [closure_ball c hR_pos.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_cl hfront hz_clos

/-- **Unconditional Jensen Zero-Count Bound on Concentric Disks (`0 < R₁ < R`):**
For ANY entire `F` with `F c ≠ 0` and `‖F z‖ ≤ M` on `Metric.sphere c R`, the total
multiplicity-weighted zero count of `F` in `Metric.closedBall c R₁` satisfies:
`∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℝ) ≤ Real.log (M / ‖F c‖) / Real.log (R / R₁)`. -/
theorem jensen_zero_count_bound
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hFc : F c ≠ 0)
    {R₁ R M : ℝ} (hR₁ : 0 < R₁) (hR₁R : R₁ < R)
    (Z : Finset ℂ)
    (hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c R₁ ∧ F z = 0)
    (hM : ∀ z ∈ Metric.sphere c R, ‖F z‖ ≤ M) :
    (∑ ρ ∈ Z, (analyticOrderNatAt F ρ : ℝ)) ≤
      Real.log (M / ‖F c‖) / Real.log (R / R₁) := by
  have hR_pos : 0 < R := lt_trans hR₁ hR₁R
  have hprops := blaschkeQuotient_properties hF hFc hR₁ hR₁R Z hZ_iff
  have hG_le := norm_blaschkeQuotient_le hF hFc hR₁ hR₁R Z hZ_iff hM c
    (Metric.mem_closedBall_self hR_pos.le)
  have hfac_c := hprops.2.1 c (Metric.mem_closedBall_self hR_pos.le)
  have hB_le : ‖blaschkeProduct c R F Z c‖ ≤ (R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) := by
    unfold blaschkeProduct
    rw [norm_prod]
    calc ∏ ρ ∈ Z, ‖blaschkeFactor c R ρ c ^ analyticOrderNatAt F ρ‖
        = ∏ ρ ∈ Z, (‖ρ - c‖ / R) ^ analyticOrderNatAt F ρ := by
          refine Finset.prod_congr rfl fun ρ _ => ?_
          rw [norm_pow, norm_blaschkeFactor_center hR_pos]
      _ ≤ ∏ ρ ∈ Z, (R₁ / R) ^ analyticOrderNatAt F ρ := by
          gcongr with ρ hρ
          have hle : ‖ρ - c‖ ≤ R₁ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_iff ρ).mp hρ).1
          exact hle
      _ = (R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hFc_pos : 0 < ‖F c‖ := norm_pos_iff.mpr hFc
  have hG_nn : 0 ≤ ‖blaschkeQuotient c R F Z c‖ := norm_nonneg _
  have hB_nn : 0 ≤ ‖blaschkeProduct c R F Z c‖ := norm_nonneg _
  have hM_nn : 0 ≤ M := le_trans hG_nn hG_le
  have hFc_le : ‖F c‖ ≤ M * (R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) := by
    have hnorm := congrArg norm hfac_c
    rw [norm_mul] at hnorm
    calc ‖F c‖ = ‖blaschkeQuotient c R F Z c‖ * ‖blaschkeProduct c R F Z c‖ := hnorm
      _ ≤ M * (R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) :=
          mul_le_mul hG_le hB_le hB_nn hM_nn
  have hpow_pos : 0 < (R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) := by positivity
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) hM_nn
    rw [hM0, zero_mul] at hFc_le
    linarith
  have hratio_gt1 : 1 < R / R₁ := (one_lt_div hR₁).mpr hR₁R
  have hlog_pos : 0 < Real.log (R / R₁) := Real.log_pos hratio_gt1
  have hmul_le : (R / R₁) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) ≤ M / ‖F c‖ := by
    have hinv : (R / R₁) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ) =
        ((R₁ / R) ^ (∑ ρ ∈ Z, analyticOrderNatAt F ρ))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, le_div_iff₀ hFc_pos, inv_mul_le_iff₀ hpow_pos, mul_comm]
    exact hFc_le
  have hlog_le := Real.log_le_log (by positivity) hmul_le
  rw [Real.log_pow] at hlog_le
  rw [le_div_iff₀ hlog_pos]
  simpa [Nat.cast_sum] using hlog_le

end GeometricSingularityLoop
