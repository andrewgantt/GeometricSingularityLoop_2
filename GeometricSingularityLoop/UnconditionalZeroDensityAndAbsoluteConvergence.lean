module

public import GeometricSingularityLoop.UnconditionalGuinandWeilExplicitFormula

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Subtype of All Non-Trivial Critical-Strip Zeros of the Riemann Zeta Function:** -/
abbrev CriticalStripZero : Type :=
  {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0}

/-- **Schwarz Reflection of `zetaMulSubOne` (`zetaMulSubOne (conj s) = conj (zetaMulSubOne s)`):** -/
theorem zetaMulSubOne_conj (s : ℂ) :
    zetaMulSubOne (starRingEnd ℂ s) = starRingEnd ℂ (zetaMulSubOne s) := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by
      have := congrArg (starRingEnd ℂ) h; simpa using this)
    rw [zetaMulSubOne_of_ne_one hs1, zetaMulSubOne_of_ne_one hcs1, riemannZeta_conj hs1,
        map_mul, map_sub, map_one]

/-- **Analyticity of the Schwarz-Reflected Function `w ↦ conj (g (conj w))`:** -/
theorem analyticAt_conj_comp_conj {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ z) := by
  obtain ⟨r, hr_pos, hdiff⟩ : ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ g (Metric.ball z r) := by
    have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
      hg.eventually_analyticAt.mono fun _ h => h.differentiableAt
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨r, hr_pos, fun w hw => (hr (by simpa [Metric.mem_ball] using hw)).differentiableWithinAt⟩
  have hdiff_conj :
      DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (g (starRingEnd ℂ w)))
        (Metric.ball (starRingEnd ℂ z) r) := by
    intro w hw
    have hcw : starRingEnd ℂ w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have heq : starRingEnd ℂ w - z = starRingEnd ℂ (w - starRingEnd ℂ z) := by
        rw [map_sub, Complex.conj_conj]
      rw [heq, Complex.norm_conj]
      exact hw
    have hd_at : HasDerivAt g (_root_.deriv g (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hcw)).hasDerivAt
    have hd_c :
        HasDerivAt (fun u : ℂ => starRingEnd ℂ (g (starRingEnd ℂ u)))
          (starRingEnd ℂ (_root_.deriv g (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_isLittleO] at hd_at ⊢
      rw [Asymptotics.isLittleO_iff] at hd_at ⊢
      intro ε hε
      have hev := hd_at hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun u hu => ?_⟩
      have hcu : dist (starRingEnd ℂ u) (starRingEnd ℂ w) < δ := by
        rw [dist_eq_norm, ← map_sub, Complex.norm_conj]
        simpa [dist_eq_norm] using hu
      have hspec := hδ hcu
      have hnorm1 :
          ‖starRingEnd ℂ (g (starRingEnd ℂ u)) - starRingEnd ℂ (g (starRingEnd ℂ w)) -
              (u - w) • starRingEnd ℂ (_root_.deriv g (starRingEnd ℂ w))‖ =
          ‖g (starRingEnd ℂ u) - g (starRingEnd ℂ w) -
              (starRingEnd ℂ u - starRingEnd ℂ w) • _root_.deriv g (starRingEnd ℂ w)‖ := by
        have hmul : (u - w) * starRingEnd ℂ (_root_.deriv g (starRingEnd ℂ w)) =
            starRingEnd ℂ ((starRingEnd ℂ u - starRingEnd ℂ w) * _root_.deriv g (starRingEnd ℂ w)) := by
          rw [map_mul, map_sub, Complex.conj_conj, Complex.conj_conj]
        rw [smul_eq_mul, smul_eq_mul, ← map_sub, hmul, ← map_sub, Complex.norm_conj]
      have hnorm2 : ‖starRingEnd ℂ u - starRingEnd ℂ w‖ = ‖u - w‖ := by
        rw [← map_sub, Complex.norm_conj]
      rw [hnorm1, ← hnorm2]
      exact hspec
    exact hd_c.differentiableAt.differentiableWithinAt
  exact hdiff_conj.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))

/-- **Conjugation Invariance of Analytic Zero Multiplicity (`zetaZeroOrder (conj ρ) = zetaZeroOrder ρ`):** -/
theorem zetaZeroOrder_conj (ρ : ℂ) :
    zetaZeroOrder (starRingEnd ℂ ρ) = zetaZeroOrder ρ := by
  have ha := analyticOnNhd_zetaMulSubOne ρ (mem_univ ρ)
  have hne := analyticOrderAt_zetaMulSubOne_ne_top ρ
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hne
  let g' : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hg'_an : AnalyticAt ℂ g' (starRingEnd ℂ ρ) := analyticAt_conj_comp_conj hg_an
  have hg'_ne : g' (starRingEnd ℂ ρ) ≠ 0 := by
    dsimp [g']; rw [Complex.conj_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr hg_ne
  have hfg' : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      zetaMulSubOne w = (w - starRingEnd ℂ ρ) ^ zetaZeroOrder ρ • g' w := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hfg
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun w hw => ?_⟩
    have hcw : dist (starRingEnd ℂ w) ρ < δ := by
      rw [dist_eq_norm] at hw ⊢
      have : starRingEnd ℂ w - ρ = starRingEnd ℂ (w - starRingEnd ℂ ρ) := by
        rw [map_sub, Complex.conj_conj]
      rw [this, Complex.norm_conj]; exact hw
    have hspec := hδ hcw
    have hconj := congrArg (starRingEnd ℂ) hspec
    rw [← zetaMulSubOne_conj, Complex.conj_conj] at hconj
    simpa [g', smul_eq_mul, zetaZeroOrder, map_mul, map_pow, map_sub] using hconj
  have ha_c := analyticOnNhd_zetaMulSubOne (starRingEnd ℂ ρ) (mem_univ _)
  have hne_c := analyticOrderAt_zetaMulSubOne_ne_top (starRingEnd ℂ ρ)
  exact (ha_c.analyticOrderNatAt_eq_iff hne_c).mpr ⟨g', hg'_an, hg'_ne, hfg'⟩

/-- **Functional-Equation Invariance of Analytic Zero Multiplicity (`zetaZeroOrder (1 - ρ) = zetaZeroOrder ρ`):** -/
theorem zetaZeroOrder_one_sub {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    zetaZeroOrder (1 - ρ) = zetaZeroOrder ρ := by
  have ha := analyticOnNhd_zetaMulSubOne ρ (mem_univ ρ)
  have hne := analyticOrderAt_zetaMulSubOne_ne_top ρ
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hne
  have hρ0 : ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have h1ρ0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  have h1ρ1 : 1 - ρ ≠ 1 := fun h => hρ0 (by linear_combination -h)
  have hGρ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hG1ρ : Complex.Gammaℝ (1 - ρ) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hG_an_at : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gammaℝ z := fun z hz => by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ Complex.Gammaℝ {w : ℂ | 0 < w.re} := fun w hw => by
      have hw_pos : 0 < w.re := hw
      have hne0 : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m h => by
        have := congrArg Complex.re h
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w := by
        have heq : (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) =
            fun u => Complex.exp (((Real.log Real.pi : ℝ) : ℂ) * (-u / 2)) := by
          ext u
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
              Complex.ofReal_log Real.pi_pos.le]
        rw [heq]
        exact (Complex.differentiable_exp.comp
          (differentiable_const _ |>.mul (differentiable_neg.div_const 2))).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) w :=
        (Complex.differentiableAt_Gamma _ hne0).comp w (differentiableAt_id.div_const 2)
      have hfun : Complex.Gammaℝ = fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) := by
        ext u; exact Complex.Gammaℝ_def u
      rw [hfun]
      exact (hd1.mul hd2).differentiableWithinAt
    exact hdiff.analyticAt (hopen.mem_nhds hz)
  let Φ : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ zetaZeroOrder ρ * ((w - 1) * Complex.Gammaℝ (1 - w) / (Complex.Gammaℝ w * (-w))) * g (1 - w)
  have hΦ_an : AnalyticAt ℂ Φ (1 - ρ) := by
    have h1w : AnalyticAt ℂ (fun w : ℂ => 1 - w) (1 - ρ) := analyticAt_const.sub analyticAt_id
    have hG1 : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (1 - w)) (1 - ρ) := by
      change AnalyticAt ℂ (Complex.Gammaℝ ∘ fun w : ℂ => 1 - w) (1 - ρ)
      exact (by simpa [sub_sub_cancel] using hG_an_at ρ h0 :
        AnalyticAt ℂ Complex.Gammaℝ ((fun w : ℂ => 1 - w) (1 - ρ))).comp h1w
    have hG2 : AnalyticAt ℂ Complex.Gammaℝ (1 - ρ) := hG_an_at (1 - ρ) (by simp; linarith)
    have hg_comp : AnalyticAt ℂ (fun w : ℂ => g (1 - w)) (1 - ρ) := by
      change AnalyticAt ℂ (g ∘ fun w : ℂ => 1 - w) (1 - ρ)
      exact (by simpa [sub_sub_cancel] using hg_an :
        AnalyticAt ℂ g ((fun w : ℂ => 1 - w) (1 - ρ))).comp h1w
    have hden_ne : Complex.Gammaℝ (1 - ρ) * (-(1 - ρ)) ≠ 0 :=
      mul_ne_zero hG1ρ (neg_ne_zero.mpr h1ρ0)
    have hrat : AnalyticAt ℂ
        (fun w : ℂ => (w - 1) * Complex.Gammaℝ (1 - w) / (Complex.Gammaℝ w * (-w))) (1 - ρ) :=
      ((analyticAt_id.sub analyticAt_const).mul hG1).div (hG2.mul analyticAt_id.neg) hden_ne
    exact (analyticAt_const.mul hrat).mul hg_comp
  have hΦ_ne : Φ (1 - ρ) ≠ 0 := by
    dsimp only [Φ]
    rw [sub_sub_cancel]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) hg_ne
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1ρ1) hGρ)
      (mul_ne_zero hG1ρ (neg_ne_zero.mpr h1ρ0))
  have hfg_1 : ∀ᶠ w in 𝓝 (1 - ρ),
      zetaMulSubOne w = (w - (1 - ρ)) ^ zetaZeroOrder ρ • Φ w := by
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have h1ρ_mem : 1 - ρ ∈ {w : ℂ | 0 < w.re ∧ w.re < 1} := ⟨by simp; linarith, by simp; linarith⟩
    have hcomp_ev : ∀ᶠ w in 𝓝 (1 - ρ), zetaMulSubOne (1 - w) = ((1 - w) - ρ) ^ zetaZeroOrder ρ * g (1 - w) := by
      have htend : Tendsto (fun w : ℂ => 1 - w) (𝓝 (1 - ρ)) (𝓝 ρ) := by
        have hc : Continuous (fun w : ℂ => (1 : ℂ) - w) := continuous_const.sub continuous_id
        simpa [sub_sub_cancel] using hc.continuousAt (x := 1 - ρ) |>.tendsto
      exact htend.eventually (hfg.mono fun u hu => by simpa [smul_eq_mul, zetaZeroOrder] using hu)
    filter_upwards [hopen.mem_nhds h1ρ_mem, hcomp_ev] with w ⟨hw0, hw1⟩ hgw
    have hw_ne0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hw_ne1 : w ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have h1w_ne0 : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
    have h1w_ne1 : 1 - w ≠ 1 := fun h => hw_ne0 (by linear_combination -h)
    have hGw : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw0
    have hG1w : Complex.Gammaℝ (1 - w) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hrel : zetaMulSubOne w =
        (w - 1) * Complex.Gammaℝ (1 - w) / (Complex.Gammaℝ w * (-w)) * zetaMulSubOne (1 - w) := by
      rw [zetaMulSubOne_of_ne_one hw_ne1, zetaMulSubOne_of_ne_one h1w_ne1,
          riemannZeta_def_of_ne_zero hw_ne0, riemannZeta_def_of_ne_zero h1w_ne0,
          completedRiemannZeta_one_sub]
      have hsub1 : 1 - w - 1 = -w := by ring
      rw [hsub1]
      have hnw : -w ≠ 0 := neg_ne_zero.mpr hw_ne0
      field_simp [hGw, hG1w, hnw]
    rw [hrel, hgw, smul_eq_mul]
    have hpow : ((1 - w) - ρ) ^ zetaZeroOrder ρ =
        (-1 : ℂ) ^ zetaZeroOrder ρ * (w - (1 - ρ)) ^ zetaZeroOrder ρ := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow]
    dsimp only [Φ]
    ring
  have ha_1 := analyticOnNhd_zetaMulSubOne (1 - ρ) (mem_univ _)
  have hne_1 := analyticOrderAt_zetaMulSubOne_ne_top (1 - ρ)
  exact (ha_1.analyticOrderNatAt_eq_iff hne_1).mpr ⟨Φ, hΦ_an, hΦ_ne, hfg_1⟩

/-- **Finite Set of Critical-Strip Zeros in the `n`-th Unit Imaginary Band (`n ≤ |ρ.im| < n + 1`):** -/
theorem finite_unitBandZeros (n : ℕ) :
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧
      riemannZeta ρ = 0}.Finite := by
  let K : Set ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.symm ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.toHomeomorph.symm.continuous
  refine (finite_zeta_zeros_in_compact hK).subset fun ρ hρ => ?_
  refine ⟨?_, ?_, hρ.2.2.2.2⟩
  · refine ⟨(ρ.re, ρ.im), ⟨⟨le_of_lt hρ.1, le_of_lt hρ.2.1⟩, ?_⟩, ?_⟩
    · have habs := abs_lt.mp hρ.2.2.2.1
      exact ⟨le_of_lt habs.1, le_of_lt habs.2⟩
    · apply Complex.ext <;> simp
  · intro h1; have := congrArg Complex.re h1; simp at this; linarith [hρ.2.1]

/-- **Canonical `Finset ℂ` of All Critical-Strip Zeros in the `n`-th Unit Imaginary Band:** -/
noncomputable def unitBandZeros (n : ℕ) : Finset ℂ :=
  (finite_unitBandZeros n).toFinset

theorem mem_unitBandZeros_iff (n : ℕ) (ρ : ℂ) :
    ρ ∈ unitBandZeros n ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ riemannZeta ρ = 0 :=
  (finite_unitBandZeros n).mem_toFinset

/-- **Unconditional Unit-Band Riemann–von Mangoldt Zero-Count Bound (`O(log(n + 2))`):**
Proves with ZERO hypotheses that there exists `A_rvm > 0` such that for every `n : ℕ`,
`∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ) ≤ A_rvm * Real.log ((n : ℝ) + 2)`. -/
theorem exists_unconditional_unitBand_zero_count :
    ∃ A_rvm : ℝ, 0 < A_rvm ∧ ∀ n : ℕ,
      (∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ)) ≤ A_rvm * Real.log ((n : ℝ) + 2) := by
  classical
  obtain ⟨C_em, hC_em, hbound_em⟩ := exists_unconditional_quadratic_growth_rightStrip
  have hlog_ratio_pos : 0 < Real.log ((39 / 20 : ℝ) / (38 / 20)) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L_const : ℝ := Real.log (4 * C_em) + 2 * Real.log 4
  have hL_nn : 0 ≤ L_const := by
    dsimp [L_const]
    have h1 : 0 ≤ Real.log (4 * C_em) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  let A_q : ℝ := (L_const / Real.log 2 + 2) / Real.log ((39 / 20 : ℝ) / (38 / 20))
  have hAq_pos : 0 < A_q := by
    dsimp [A_q]
    have h1 : 0 ≤ L_const / Real.log 2 := div_nonneg hL_nn hlog2_pos.le
    positivity
  refine ⟨4 * A_q, by positivity, fun n => ?_⟩
  let c : ℂ := (2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hFc_ge : (1 / 4 : ℝ) ≤ ‖zetaMulSubOne c‖ :=
    norm_zetaMulSubOne_two_add_im_ge_quarter ((n : ℝ) + 1 / 2)
  have hFc_ne : zetaMulSubOne c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hFc_ge; linarith
  have hZ_fin : (Metric.closedBall c (38 / 20) ∩ {z : ℂ | zetaMulSubOne z = 0}).Finite :=
    finite_zeros_in_compact_of_entire differentiable_zetaMulSubOne hFc_ne (isCompact_closedBall c _)
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_iff : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall c (38 / 20) ∧ zetaMulSubOne z = 0 :=
    fun z => hZ_fin.mem_toFinset
  let M : ℝ := C_em * (4 * ((n : ℝ) + 2)) ^ 2
  have hM_sph : ∀ w ∈ Metric.sphere c (39 / 20), ‖zetaMulSubOne w‖ ≤ M := by
    intro w hw
    have hw_eq : ‖w - c‖ = 39 / 20 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_re_abs : |w.re - 2| ≤ 39 / 20 := by
      have h := Complex.abs_re_le_norm (w - c)
      rw [hw_eq] at h
      simpa [c] using h
    have hw_im_abs : |w.im - ((n : ℝ) + 1 / 2)| ≤ 39 / 20 := by
      have h := Complex.abs_im_le_norm (w - c)
      rw [hw_eq] at h
      simpa [c] using h
    have hre_lo : (1 / 20 : ℝ) ≤ w.re := by linarith [(abs_le.mp hw_re_abs).1]
    have hre_hi : w.re ≤ 4 := by linarith [(abs_le.mp hw_re_abs).2]
    have him_le : 1 + |w.im| ≤ 4 * ((n : ℝ) + 2) := by
      have h1 : |w.im| ≤ (n : ℝ) + 1 / 2 + 39 / 20 := by
        have := (abs_le.mp hw_im_abs).1
        have := (abs_le.mp hw_im_abs).2
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [abs_le]; constructor <;> linarith
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖zetaMulSubOne w‖ ≤ C_em * (1 + |w.im|) ^ 2 := hbound_em w hre_lo hre_hi
      _ ≤ C_em * (4 * ((n : ℝ) + 2)) ^ 2 := by gcongr
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hn2_ge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) hn2_ge2
  have hlog_ratio : Real.log (M / ‖zetaMulSubOne c‖) ≤ (L_const / Real.log 2 + 2) * Real.log ((n : ℝ) + 2) := by
    have hle1 : M / ‖zetaMulSubOne c‖ ≤ 4 * C_em * (4 * ((n : ℝ) + 2)) ^ 2 := by
      have h1 : (4 : ℝ)⁻¹ ≤ ‖zetaMulSubOne c‖ := by norm_num; exact hFc_ge
      have h2 := div_le_div_of_nonneg_left hM_pos.le (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) h1
      simpa [M, div_inv_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h2
    have hlog1 := Real.log_le_log (div_pos hM_pos (norm_pos_iff.mpr hFc_ne)) hle1
    have hlog_eq : Real.log (4 * C_em * (4 * ((n : ℝ) + 2)) ^ 2) =
        L_const + 2 * Real.log ((n : ℝ) + 2) := by
      have h1 := Real.log_mul (show (4 : ℝ) * C_em ≠ 0 by linarith)
        (show (4 * ((n : ℝ) + 2)) ^ 2 ≠ 0 by positivity)
      have h2 := Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num)
        (show ((n : ℝ) + 2) ≠ 0 by positivity)
      rw [h1, Real.log_pow, h2]
      dsimp [L_const]; ring
    rw [hlog_eq] at hlog1
    have hL_le : L_const ≤ (L_const / Real.log 2) * Real.log ((n : ℝ) + 2) := by
      have h1 : L_const = (L_const / Real.log 2) * Real.log 2 := by
        field_simp [hlog2_pos.ne']
      calc L_const = (L_const / Real.log 2) * Real.log 2 := h1
        _ ≤ (L_const / Real.log 2) * Real.log ((n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hL_nn hlog2_pos.le)
    linarith
  have hZ_sum : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ)) ≤ A_q * Real.log ((n : ℝ) + 2) := by
    have hj := jensen_zero_count_bound differentiable_zetaMulSubOne hFc_ne
      (by norm_num : (0 : ℝ) < 38 / 20) (by norm_num : (38 / 20 : ℝ) < 39 / 20) Z hZ_iff hM_sph
    calc (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ))
        ≤ Real.log (M / ‖zetaMulSubOne c‖) / Real.log ((39 / 20 : ℝ) / (38 / 20)) := hj
      _ ≤ ((L_const / Real.log 2 + 2) * Real.log ((n : ℝ) + 2)) / Real.log ((39 / 20 : ℝ) / (38 / 20)) :=
          div_le_div_of_nonneg_right hlog_ratio hlog_ratio_pos.le
      _ = A_q * Real.log ((n : ℝ) + 2) := by dsimp [A_q]; ring
  -- Helper: any zero in `[1/2, 1) × [n, n + 1]` belongs to `Z`
  have hmem_Z : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re < 1 →
      (n : ℝ) ≤ w.im → w.im < (n : ℝ) + 1 → riemannZeta w = 0 → w ∈ Z := by
    intro w hw_re1 hw_re2 hw_im1 hw_im2 hwz
    rw [hZ_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖w - c‖ ^ 2 ≤ (38 / 20 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [c, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
          zero_add]
        have hx1 : -3 / 2 ≤ w.re - 2 := by linarith
        have hx2 : w.re - 2 ≤ -1 := by linarith
        have hy1 : -1 / 2 ≤ w.im - ((n : ℝ) + 1 / 2) := by linarith
        have hy2 : w.im - ((n : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
        nlinarith
      nlinarith [norm_nonneg (w - c)]
    · have hw1 : w ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      rw [zetaMulSubOne_of_ne_one hw1, hwz, mul_zero]
  -- Partition `unitBandZeros n` into 4 quadrants, each injecting into `Z` preserving `zetaZeroOrder`
  let Q1 := (unitBandZeros n).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ 0 ≤ ρ.im)
  let Q2 := (unitBandZeros n).filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.im < 0)
  let Q3 := (unitBandZeros n).filter (fun ρ => ρ.re < (1 / 2 : ℝ) ∧ 0 ≤ ρ.im)
  let Q4 := (unitBandZeros n).filter (fun ρ => ρ.re < (1 / 2 : ℝ) ∧ ρ.im < 0)
  have hQ1 : (∑ ρ ∈ Q1, (zetaZeroOrder ρ : ℝ)) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
    rcases Finset.mem_filter.mp hρ with ⟨hmem, hre, him⟩
    rcases (mem_unitBandZeros_iff n ρ).mp hmem with ⟨_, h1, hlo, hhi, hz⟩
    rw [abs_of_nonneg him] at hlo hhi
    exact hmem_Z ρ hre h1 hlo hhi hz
  have hQ2 : (∑ ρ ∈ Q2, (zetaZeroOrder ρ : ℝ)) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := by
    have hinj : Set.InjOn (starRingEnd ℂ) (Q2 : Set ℂ) := fun _ _ _ _ h => (starRingEnd ℂ).injective h
    have hmap : ∀ ρ ∈ Q2, starRingEnd ℂ ρ ∈ Z := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hmem, hre, him⟩
      rcases (mem_unitBandZeros_iff n ρ).mp hmem with ⟨_, h1, hlo, hhi, hz⟩
      rw [abs_of_neg him] at hlo hhi
      have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hzc : riemannZeta (starRingEnd ℂ ρ) = 0 := by rw [riemannZeta_conj hρ1, hz, map_zero]
      exact hmem_Z (starRingEnd ℂ ρ) (by simpa using hre) (by simpa using h1)
        (by simpa using hlo) (by simpa using hhi) hzc
    calc (∑ ρ ∈ Q2, (zetaZeroOrder ρ : ℝ))
        = ∑ ρ ∈ Q2, (zetaZeroOrder (starRingEnd ℂ ρ) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [zetaZeroOrder_conj]
      _ = ∑ w ∈ Q2.image (starRingEnd ℂ), (zetaZeroOrder w : ℝ) :=
          (Finset.sum_image (f := fun w : ℂ => (zetaZeroOrder w : ℝ))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ w ∈ Z, (zetaZeroOrder w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hQ3 : (∑ ρ ∈ Q3, (zetaZeroOrder ρ : ℝ)) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := by
    let φ : ℂ → ℂ := fun ρ => 1 - starRingEnd ℂ ρ
    have hφ_inj : Function.Injective φ := fun a b h => by
      have : starRingEnd ℂ a = starRingEnd ℂ b := by dsimp [φ] at h; linear_combination -h
      exact (starRingEnd ℂ).injective this
    have hmap : ∀ ρ ∈ Q3, φ ρ ∈ Z := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hmem, hre, him⟩
      rcases (mem_unitBandZeros_iff n ρ).mp hmem with ⟨h0, h1, hlo, hhi, hz⟩
      rw [abs_of_nonneg him] at hlo hhi
      have hρ0 : ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h1ρ0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
      have h1ρ1 : 1 - ρ ≠ 1 := fun h => hρ0 (by linear_combination -h)
      have hz1ρ : riemannZeta (1 - ρ) = 0 := by
        have hGρ := Complex.Gammaℝ_ne_zero_of_re_pos h0
        have hc0 : completedRiemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0] at hz
          exact (div_eq_zero_iff.mp hz).resolve_right hGρ
        rw [riemannZeta_def_of_ne_zero h1ρ0, completedRiemannZeta_one_sub, hc0, zero_div]
      have hφ_eq : φ ρ = starRingEnd ℂ (1 - ρ) := by dsimp [φ]; rw [map_sub, map_one]
      have hzφ : riemannZeta (φ ρ) = 0 := by rw [hφ_eq, riemannZeta_conj h1ρ1, hz1ρ, map_zero]
      exact hmem_Z (φ ρ) (by simp [φ]; linarith) (by simp [φ]; linarith)
        (by simp [φ]; linarith) (by simp [φ]; linarith) hzφ
    calc (∑ ρ ∈ Q3, (zetaZeroOrder ρ : ℝ))
        = ∑ ρ ∈ Q3, (zetaZeroOrder (φ ρ) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rcases (mem_unitBandZeros_iff n ρ).mp (Finset.mem_filter.mp hρ).1 with ⟨h0, h1, _, _, _⟩
          have hφ_eq : φ ρ = starRingEnd ℂ (1 - ρ) := by dsimp [φ]; rw [map_sub, map_one]
          rw [hφ_eq, zetaZeroOrder_conj, zetaZeroOrder_one_sub h0 h1]
      _ = ∑ w ∈ Q3.image φ, (zetaZeroOrder w : ℝ) :=
          (Finset.sum_image (f := fun w : ℂ => (zetaZeroOrder w : ℝ))
            (fun a _ b _ h => hφ_inj h)).symm
      _ ≤ ∑ w ∈ Z, (zetaZeroOrder w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hQ4 : (∑ ρ ∈ Q4, (zetaZeroOrder ρ : ℝ)) ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) := by
    let ψ : ℂ → ℂ := fun ρ => 1 - ρ
    have hψ_inj : Function.Injective ψ := fun a b h => by dsimp [ψ] at h; linear_combination -h
    have hmap : ∀ ρ ∈ Q4, ψ ρ ∈ Z := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hmem, hre, him⟩
      rcases (mem_unitBandZeros_iff n ρ).mp hmem with ⟨h0, h1, hlo, hhi, hz⟩
      rw [abs_of_neg him] at hlo hhi
      have hρ0 : ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h1ρ0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
      have hz1ρ : riemannZeta (1 - ρ) = 0 := by
        have hGρ := Complex.Gammaℝ_ne_zero_of_re_pos h0
        have hc0 : completedRiemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0] at hz
          exact (div_eq_zero_iff.mp hz).resolve_right hGρ
        rw [riemannZeta_def_of_ne_zero h1ρ0, completedRiemannZeta_one_sub, hc0, zero_div]
      exact hmem_Z (ψ ρ) (by simp [ψ]; linarith) (by simp [ψ]; linarith)
        (by simp [ψ]; linarith) (by simp [ψ]; linarith) hz1ρ
    calc (∑ ρ ∈ Q4, (zetaZeroOrder ρ : ℝ))
        = ∑ ρ ∈ Q4, (zetaZeroOrder (ψ ρ) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rcases (mem_unitBandZeros_iff n ρ).mp (Finset.mem_filter.mp hρ).1 with ⟨h0, h1, _, _, _⟩
          exact (congrArg (Nat.cast (R := ℝ)) (zetaZeroOrder_one_sub h0 h1)).symm
      _ = ∑ w ∈ Q4.image ψ, (zetaZeroOrder w : ℝ) :=
          (Finset.sum_image (f := fun w : ℂ => (zetaZeroOrder w : ℝ))
            (fun a _ b _ h => hψ_inj h)).symm
      _ ≤ ∑ w ∈ Z, (zetaZeroOrder w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hcover : unitBandZeros n ⊆ Q1 ∪ Q2 ∪ Q3 ∪ Q4 := by
    intro ρ hρ
    by_cases hre : (1 / 2 : ℝ) ≤ ρ.re <;> by_cases him : 0 ≤ ρ.im
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hρ, hre, him⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hρ, hre, lt_of_not_ge him⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hρ, lt_of_not_ge hre, him⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hρ, lt_of_not_ge hre, lt_of_not_ge him⟩)
  have hsub_le :
      (∑ ρ ∈ unitBandZeros n, (zetaZeroOrder ρ : ℝ)) ≤
        (∑ ρ ∈ Q1, (zetaZeroOrder ρ : ℝ)) + (∑ ρ ∈ Q2, (zetaZeroOrder ρ : ℝ)) +
        (∑ ρ ∈ Q3, (zetaZeroOrder ρ : ℝ)) + (∑ ρ ∈ Q4, (zetaZeroOrder ρ : ℝ)) := by
    have hsum_union : ∀ s t : Finset ℂ,
        (∑ ρ ∈ s ∪ t, (zetaZeroOrder ρ : ℝ)) ≤
          (∑ ρ ∈ s, (zetaZeroOrder ρ : ℝ)) + (∑ ρ ∈ t, (zetaZeroOrder ρ : ℝ)) := fun s t => by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun ρ => (zetaZeroOrder ρ : ℝ))
      have hnn : (0 : ℝ) ≤ ∑ ρ ∈ s ∩ t, (zetaZeroOrder ρ : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => (zetaZeroOrder ρ : ℝ))
      hcover (fun _ _ _ => Nat.cast_nonneg _)
    have h1 := hsum_union (Q1 ∪ Q2 ∪ Q3) Q4
    have h2 := hsum_union (Q1 ∪ Q2) Q3
    have h3 := hsum_union Q1 Q2
    linarith
  linarith

/-- **Unconditional Global Convergence of `∑' ρ : CriticalStripZero, ord_ρ(ζ) / (1 + |ρ.im|)²`:** -/
theorem summable_criticalStripZero_inv_one_add_sq :
    Summable (fun ρ : CriticalStripZero => (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by
  classical
  obtain ⟨A_rvm, hA_pos, hA_bound⟩ := exists_unconditional_unitBand_zero_count
  -- Show `∑' n, A_rvm * log (n + 2) / (n + 1)² < ∞` via `log (n + 2) ≤ 2 * (n + 2)^(1/2)`
  have hband_sum : Summable (fun n : ℕ => A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ))⁻¹ ^ 2) := by
    have hbase : Summable (fun n : ℕ => (4 * A_rvm) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
      have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 1).mpr h
      exact (hshift.congr fun n => by
        rw [Nat.cast_add, Nat.cast_one,
            Real.rpow_neg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]).mul_left (4 * A_rvm)
    refine hbase.of_nonneg_of_le (fun n => by
      have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity) (fun n => ?_)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_sqrt : Real.log ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (((n : ℝ) + 2) ^ (1 / 2 : ℝ)) ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)) (by linarith)
      rw [Real.log_rpow (by positivity)] at h1
      linarith
    have hsqrt_le : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have hle : (n : ℝ) + 2 ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((n : ℝ) + 2) ^ (1 / 2 : ℝ)
          ≤ (4 * ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) hn1_pos.le
        _ = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
            have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            rw [h4]
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by linarith
    have hpow_comb : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (1 + (n : ℝ))⁻¹ ^ 2 = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg hn1_pos.le, ← Real.rpow_add hn1_pos]
      congr 1; norm_num
    calc A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ))⁻¹ ^ 2
        ≤ A_rvm * (4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * (1 + (n : ℝ))⁻¹ ^ 2 := by
          gcongr
      _ = (4 * A_rvm) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (1 + (n : ℝ))⁻¹ ^ 2) := by ring
      _ = (4 * A_rvm) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hpow_comb]
  refine summable_of_sum_le
    (c := ∑' n : ℕ, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ))⁻¹ ^ 2)
    (fun _ => by positivity) (fun F => ?_)
  let bands : Finset ℕ := F.image (fun ρ => Nat.floor |ρ.val.im|)
  have hgroup :
      ∑ ρ ∈ F, (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2 =
        ∑ n ∈ bands, ∑ ρ ∈ F.filter (fun ρ => Nat.floor |ρ.val.im| = n),
          (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem _ hρ) _).symm
  rw [hgroup]
  calc ∑ n ∈ bands, ∑ ρ ∈ F.filter (fun ρ => Nat.floor |ρ.val.im| = n),
          (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2
      ≤ ∑ n ∈ bands, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ))⁻¹ ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        let Fn := F.filter (fun ρ => Nat.floor |ρ.val.im| = n)
        have hle_band : ∀ ρ ∈ Fn,
            (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2 ≤
              (zetaZeroOrder ρ.val : ℝ) * (1 + (n : ℝ))⁻¹ ^ 2 := fun ρ hρ => by
          have hfl : Nat.floor |ρ.val.im| = n := (Finset.mem_filter.mp hρ).2
          have hn_le : (n : ℝ) ≤ |ρ.val.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
          have hinv : (1 + |ρ.val.im|)⁻¹ ≤ (1 + (n : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
          gcongr
        have hsub : Fn.image Subtype.val ⊆ unitBandZeros n := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨ρ, hρ, rfl⟩
          have hfl : Nat.floor |ρ.val.im| = n := (Finset.mem_filter.mp hρ).2
          rw [mem_unitBandZeros_iff]
          exact ⟨ρ.property.1, ρ.property.2.1,
            by rw [← hfl]; exact Nat.floor_le (abs_nonneg _),
            by rw [← hfl]; exact Nat.lt_floor_add_one _, ρ.property.2.2⟩
        calc ∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2
            ≤ ∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ) * (1 + (n : ℝ))⁻¹ ^ 2 :=
              Finset.sum_le_sum hle_band
          _ = (∑ ρ ∈ Fn, (zetaZeroOrder ρ.val : ℝ)) * (1 + (n : ℝ))⁻¹ ^ 2 := by
              rw [← Finset.sum_mul]
          _ = (∑ w ∈ Fn.image Subtype.val, (zetaZeroOrder w : ℝ)) * (1 + (n : ℝ))⁻¹ ^ 2 := by
              rw [Finset.sum_image (f := fun w : ℂ => (zetaZeroOrder w : ℝ))
                (fun a _ b _ h => Subtype.ext h)]
          _ ≤ (∑ w ∈ unitBandZeros n, (zetaZeroOrder w : ℝ)) * (1 + (n : ℝ))⁻¹ ^ 2 := by
              have hle_sum : (∑ w ∈ Fn.image Subtype.val, (zetaZeroOrder w : ℝ)) ≤
                  ∑ w ∈ unitBandZeros n, (zetaZeroOrder w : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
              gcongr
          _ ≤ (A_rvm * Real.log ((n : ℝ) + 2)) * (1 + (n : ℝ))⁻¹ ^ 2 := by
              gcongr; exact hA_bound n
    _ ≤ ∑' n : ℕ, A_rvm * Real.log ((n : ℝ) + 2) * (1 + (n : ℝ))⁻¹ ^ 2 :=
        hband_sum.sum_le_tsum bands fun n _ => by
          have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          positivity

/-- **Uniform Quadratic Vertical Decay of `loopMellinFourierTransform pw.f` Across the Critical Strip:** -/
theorem PaleyWienerTestFunction.exists_criticalStrip_inv_sq_bound
    (pw : PaleyWienerTestFunction) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      ‖loopMellinFourierTransform pw.f (criticalStripToSpectral ρ)‖ ≤
        C * (1 + |ρ.im|)⁻¹ ^ 2 := by
  let M₀ : ℝ := pw.stripDecayConst (1 / 2) 0
  let C₂ : ℝ := pw.stripDecayConst (1 / 2) 2
  have hM₀_nn : 0 ≤ M₀ := pw.stripDecayConst_nonneg (1 / 2) 0
  have hC₂_nn : 0 ≤ C₂ := pw.stripDecayConst_nonneg (1 / 2) 2
  let C : ℝ := 4 * max M₀ C₂
  refine ⟨C, by dsimp [C]; positivity, fun ρ h0 h1 => ?_⟩
  have hre : |ρ.re - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  by_cases him : |ρ.im| ≤ 1
  · have hb := norm_loopMellinFourierTransform_le_of_strip pw (abs_criticalStripToSpectral_im_le hre)
    have hM₀_eq : M₀ = Real.exp ((1 / 2 : ℝ) * pw.A) * ∫ u : ℝ in (-pw.A)..pw.A, ‖pw.f u‖ := rfl
    have hle_M : ‖loopMellinFourierTransform pw.f (criticalStripToSpectral ρ)‖ ≤ M₀ := by
      simpa [hM₀_eq] using hb
    have h1_le : (1 : ℝ) ≤ 4 * (1 + |ρ.im|)⁻¹ ^ 2 := by
      have hden : 1 + |ρ.im| ≤ 2 := by linarith
      have hinv : (2 : ℝ)⁻¹ ≤ (1 + |ρ.im|)⁻¹ := inv_anti₀ (by positivity) hden
      have hsq : (1 / 4 : ℝ) ≤ (1 + |ρ.im|)⁻¹ ^ 2 := by nlinarith
      linarith
    calc ‖loopMellinFourierTransform pw.f (criticalStripToSpectral ρ)‖
        ≤ M₀ := hle_M
      _ ≤ max M₀ C₂ := le_max_left _ _
      _ = max M₀ C₂ * 1 := (mul_one _).symm
      _ ≤ max M₀ C₂ * (4 * (1 + |ρ.im|)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le (le_trans hM₀_nn (le_max_left _ _))
      _ = C * (1 + |ρ.im|)⁻¹ ^ 2 := by dsimp [C]; ring
  · have him_gt : 1 < |ρ.im| := lt_of_not_ge him
    have hdec := norm_loopMellinFourierTransform_horizontal_decay pw (by linarith) hre rfl 2
    have hinv : |ρ.im|⁻¹ ≤ 2 * (1 + |ρ.im|)⁻¹ := by
      have h1 : 1 + |ρ.im| ≤ 2 * |ρ.im| := by linarith
      have h2 := inv_anti₀ (by positivity : (0 : ℝ) < |ρ.im|) (by linarith : |ρ.im| ≤ 2 * |ρ.im|)
      rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    have hinv_sq : |ρ.im|⁻¹ ^ 2 ≤ 4 * (1 + |ρ.im|)⁻¹ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hinv 2
      linarith [show (2 * (1 + |ρ.im|)⁻¹) ^ 2 = 4 * (1 + |ρ.im|)⁻¹ ^ 2 by ring]
    calc ‖loopMellinFourierTransform pw.f (criticalStripToSpectral ρ)‖
        ≤ C₂ * |ρ.im|⁻¹ ^ 2 := hdec
      _ ≤ C₂ * (4 * (1 + |ρ.im|)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hinv_sq hC₂_nn
      _ ≤ max M₀ C₂ * (4 * (1 + |ρ.im|)⁻¹ ^ 2) := by gcongr; exact le_max_right _ _
      _ = C * (1 + |ρ.im|)⁻¹ ^ 2 := by dsimp [C]; ring

/-- **Absolute Summability of the Critical-Strip Zero Spectral Sum for EVERY `PaleyWienerTestFunction`:** -/
theorem summable_criticalStripZero_paleyWiener (pw : PaleyWienerTestFunction) :
    Summable (fun ρ : CriticalStripZero =>
      (zetaZeroOrder ρ.val : ℂ) *
        loopMellinFourierTransform pw.f (criticalStripToSpectral ρ.val)) := by
  obtain ⟨C, hC_nn, hC⟩ := pw.exists_criticalStrip_inv_sq_bound
  refine Summable.of_norm_bounded (summable_criticalStripZero_inv_one_add_sq.mul_left C) fun ρ => ?_
  rw [norm_mul, Complex.norm_natCast]
  calc (zetaZeroOrder ρ.val : ℝ) * ‖loopMellinFourierTransform pw.f (criticalStripToSpectral ρ.val)‖
      ≤ (zetaZeroOrder ρ.val : ℝ) * (C * (1 + |ρ.val.im|)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (hC ρ.val ρ.property.1 ρ.property.2.1) (Nat.cast_nonneg _)
    _ = C * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by ring

/-- **UNCONDITIONAL ABSOLUTELY-CONVERGENT `tsum` FORM OF THE GUINAND–WEIL EXPLICIT FORMULA:**
For EVERY `pw : PaleyWienerTestFunction`, with ZERO extra hypotheses:
`∑' ρ : CriticalStripZero, ord_ρ(ζ) * f̂((ρ - 1/2)/i) = exactExplicitWeilFunctional pw`! -/
theorem exactExplicitWeilFunctional_eq_tsum_criticalStripZeros
    (pw : PaleyWienerTestFunction) :
    (∑' ρ : CriticalStripZero,
      (zetaZeroOrder ρ.val : ℂ) *
        loopMellinFourierTransform pw.f (criticalStripToSpectral ρ.val)) =
    exactExplicitWeilFunctional pw := by
  classical
  let term : CriticalStripZero → ℂ := fun ρ =>
    (zetaZeroOrder ρ.val : ℂ) * loopMellinFourierTransform pw.f (criticalStripToSpectral ρ.val)
  have hsum : Summable term := summable_criticalStripZero_paleyWiener pw
  -- Lift each canonical box zero set to `Finset CriticalStripZero`
  let toCSZ : ∀ k : ℕ,
      ↥(canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros ↪
        CriticalStripZero := fun k =>
    ⟨fun x => ⟨x.1,
        ((canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).in_critical_strip x.1 x.2).1,
        ((canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).in_critical_strip x.1 x.2).2,
        (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).is_zeta_zero x.1 x.2⟩,
     fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun z : CriticalStripZero => z.1) h)⟩
  let boxFinset : ℕ → Finset CriticalStripZero := fun k =>
    (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros.attach.map (toCSZ k)
  have hbox_sum : ∀ k : ℕ,
      (∑ ρ ∈ boxFinset k, term ρ) =
        finiteZeroSpectralSumWithMult pw.f
          (canonicalBoxEnclosedZeroSet (unconditionalGuinandWeilBoxSeq k)).zeros := fun k => by
    dsimp only [boxFinset, term, toCSZ]
    rw [Finset.sum_map]
    unfold finiteZeroSpectralSumWithMult
    exact Finset.sum_attach _ (fun ρ => (zetaZeroOrder ρ : ℂ) * loopMellinFourierTransform pw.f (criticalStripToSpectral ρ))
  have hbox_exhaust : ∀ F : Finset CriticalStripZero, ∀ᶠ k : ℕ in atTop, F ⊆ boxFinset k := by
    intro F
    have hper : ∀ ρ ∈ F, ∀ᶠ k : ℕ in atTop, ρ ∈ boxFinset k := fun ρ _ => by
      have hencl := eventually_mem_canonicalBoxEnclosedZeroSet
        unconditionalGuinandWeilBoxSeq tendsto_unconditionalGuinandWeilBoxSeq_T
        ρ.property.1 ρ.property.2.1 ρ.property.2.2
      filter_upwards [hencl] with k hk
      dsimp only [boxFinset]
      rw [Finset.mem_map]
      exact ⟨⟨ρ.val, hk⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hall := (Filter.eventually_all_finset F).mpr hper
    filter_upwards [hall] with k hk ρ hρ
    exact hk ρ hρ
  have htend_tsum : Tendsto (fun k : ℕ => ∑ ρ ∈ boxFinset k, term ρ) atTop (𝓝 (∑' ρ, term ρ)) := by
    have hhas : HasSum term (∑' ρ, term ρ) := hsum.hasSum
    rw [HasSum] at hhas
    have hcomp : Tendsto boxFinset atTop atTop :=
      Filter.tendsto_atTop.mpr hbox_exhaust
    exact hhas.comp hcomp
  have htend_weil : Tendsto (fun k : ℕ => ∑ ρ ∈ boxFinset k, term ρ) atTop
      (𝓝 (exactExplicitWeilFunctional pw)) := by
    simpa only [hbox_sum] using tendsto_guinandWeil_explicit_formula_unconditional pw
  exact tendsto_nhds_unique htend_tsum htend_weil

/-- **Forward Direction of Weil's 1952 Positivity Criterion (`_root_.RiemannHypothesis → ExactPaleyWienerWeilPositivity`):**
100% unconditional consequence of `exactExplicitWeilFunctional_eq_tsum_criticalStripZeros`! -/
theorem exactPaleyWienerWeilPositivity_of_riemannHypothesis
    (hRH : _root_.RiemannHypothesis) : ExactPaleyWienerWeilPositivity := by
  intro pw
  rw [← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros pw.selfConvolveUnconditional]
  have hsum := summable_criticalStripZero_paleyWiener pw.selfConvolveUnconditional
  have hre_has : HasSum
      (fun ρ : CriticalStripZero =>
        ((zetaZeroOrder ρ.val : ℂ) *
          loopMellinFourierTransform pw.selfConvolveUnconditional.f
            (criticalStripToSpectral ρ.val)).re)
      (∑' ρ : CriticalStripZero,
        (zetaZeroOrder ρ.val : ℂ) *
          loopMellinFourierTransform pw.selfConvolveUnconditional.f
            (criticalStripToSpectral ρ.val)).re :=
    Complex.reCLM.hasSum hsum.hasSum
  rw [← hre_has.tsum_eq]
  refine tsum_nonneg fun ρ => ?_
  have hhalf : ρ.val.re = 1 / 2 := by
    have hnt : ¬ ∃ n : ℕ, ρ.val = -2 * (↑n + 1) := by
      rintro ⟨n, heq⟩
      have hre := congrArg Complex.re heq
      simp at hre
      linarith [ρ.property.1, Nat.cast_nonneg (α := ℝ) n]
    have hne1 : ρ.val ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [ρ.property.2.1]
    exact hRH ρ.val ρ.property.2.2 hnt hne1
  have hspec : criticalStripToSpectral ρ.val = (ρ.val.im : ℂ) := by
    apply Complex.ext
    · simp [criticalStripToSpectral_re]
    · simp [criticalStripToSpectral_im, hhalf]
  rw [hspec]
  have hmul_re :
      ((zetaZeroOrder ρ.val : ℂ) *
        loopMellinFourierTransform pw.selfConvolveUnconditional.f (ρ.val.im : ℂ)).re =
      (zetaZeroOrder ρ.val : ℝ) *
        (loopMellinFourierTransform pw.selfConvolveUnconditional.f (ρ.val.im : ℂ)).re := by
    rw [show (zetaZeroOrder ρ.val : ℂ) = ((zetaZeroOrder ρ.val : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hmul_re]
  have hself :
      loopMellinFourierTransform pw.selfConvolveUnconditional.f (ρ.val.im : ℂ) =
        ((Complex.normSq (loopMellinFourierTransform pw.f (ρ.val.im : ℂ)) : ℝ) : ℂ) := by
    change loopMellinFourierTransform (weilSelfConvolution pw.f) (ρ.val.im : ℂ) = _
    exact pw.selfConvolution_transform_real_eq_normSq ρ.val.im
  rw [hself, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

end GeometricSingularityLoop
