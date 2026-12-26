module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Deriv
public import GeometricSingularityLoop.GuinandWeilAsymptoticClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Weierstrass Series Term for Digamma (`1 / (k + 1) - 1 / (s + k)`):** -/
noncomputable def weierstrassDigammaTerm (s : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) + 1)⁻¹ - (s + (k : ℂ))⁻¹

/-- **Weierstrass Series Representation of Digamma (`-γ + ∑' k, (1/(k+1) - 1/(s+k))`):** -/
noncomputable def weierstrassDigamma (s : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, weierstrassDigammaTerm s k

/-- **Algebraic Difference Identity (`(k + 1)⁻¹ - (s + k)⁻¹ = (s - 1) / ((k + 1) * (s + k))`):** -/
theorem weierstrassDigammaTerm_eq_div {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    weierstrassDigammaTerm s k =
      (s - 1) / (((k : ℂ) + 1) * (s + (k : ℂ))) := by
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have hsk : s + (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold weierstrassDigammaTerm
  field_simp [hk1, hsk]
  ring

/-- **Pointwise Norm Bound on Each Weierstrass Term (`0 < a ≤ Re(s)`):** -/
theorem norm_weierstrassDigammaTerm_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) (k : ℕ) :
    ‖weierstrassDigammaTerm s k‖ ≤
      ‖s - 1‖ / (((k : ℝ) + 1) * ((k : ℝ) + a)) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
  rw [weierstrassDigammaTerm_eq_div hs0 k, norm_div, norm_mul]
  have hk1_norm : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsk_ge : (k : ℝ) + a ≤ ‖s + (k : ℂ)‖ := by
    have hre : (s + (k : ℂ)).re = s.re + (k : ℝ) := by simp
    have h1 := Complex.re_le_norm (s + (k : ℂ))
    linarith
  rw [hk1_norm]
  have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + a) := by positivity
  refine div_le_div_of_nonneg_left (norm_nonneg _) hden_pos ?_
  exact mul_le_mul_of_nonneg_left hsk_ge (by positivity)

/-- **Summability of the Comparison Series `∑' k, 1 / ((k + 1) * (k + a))` for `0 < a`:** -/
theorem summable_inv_mul_add_pos {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + a))) := by
  have hsq : Summable (fun k : ℕ => (1 / min 1 a) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr h
      simpa [one_div] using hshift
    exact hbase.mul_left (1 / min 1 a)
  have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  refine hsq.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  have hka : min 1 a * ((k : ℝ) + 1) ≤ (k : ℝ) + a := by
    have h1 : min 1 a ≤ 1 := min_le_left _ _
    have h2 : min 1 a ≤ a := min_le_right _ _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hden_pos : 0 < min 1 a * ((k : ℝ) + 1) ^ 2 := by positivity
  have hden_le : min 1 a * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + a) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith
  calc 1 / (((k : ℝ) + 1) * ((k : ℝ) + a))
      ≤ 1 / (min 1 a * ((k : ℝ) + 1) ^ 2) :=
        one_div_le_one_div_of_le hden_pos hden_le
    _ = (1 / min 1 a) * (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [one_div_mul_one_div]

/-- **Absolute Summability of the Weierstrass Digamma Series on `{s : ℂ | 0 < s.re}`:** -/
theorem summable_weierstrassDigammaTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (weierstrassDigammaTerm s) := by
  have hdom : Summable (fun k : ℕ => ‖s - 1‖ * (1 / (((k : ℝ) + 1) * ((k : ℝ) + s.re)))) :=
    (summable_inv_mul_add_pos hs).mul_left ‖s - 1‖
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [mul_one_div]
  exact norm_weierstrassDigammaTerm_le hs le_rfl k

/-- **Holomorphicity of `weierstrassDigamma` on the Open Right Half-Plane `{s : ℂ | 0 < s.re}`:** -/
theorem differentiableOn_weierstrassDigamma :
    DifferentiableOn ℂ weierstrassDigamma {s : ℂ | 0 < s.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  -- Work on the open ball `B(z, z.re / 2)` inside `{w | z.re / 2 < w.re}`.
  let r : ℝ := z.re / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hU_open : IsOpen (Metric.ball z r) := Metric.isOpen_ball
  have hU_re : ∀ w ∈ Metric.ball z r, r < w.re := by
    intro w hw
    have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm (w - z)
    have hre_sub : (w - z).re = w.re - z.re := Complex.sub_re w z
    have h := (abs_lt.mp (lt_of_le_of_lt hre_abs hdist)).1
    dsimp [r] at h ⊢
    linarith
  have hU_bound : ∀ w ∈ Metric.ball z r, ‖w - 1‖ ≤ ‖z - 1‖ + r := by
    intro w hw
    have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ ‖z - 1‖ + r := by linarith
  have hu : Summable (fun k : ℕ => (‖z - 1‖ + r) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + r)))) :=
    (summable_inv_mul_add_pos hr).mul_left (‖z - 1‖ + r)
  have hf : ∀ k : ℕ, DifferentiableOn ℂ (fun w : ℂ => weierstrassDigammaTerm w k) (Metric.ball z r) := by
    intro k w hw
    unfold weierstrassDigammaTerm
    have hwk : w + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [hU_re w hw, Nat.cast_nonneg (α := ℝ) k]
    exact ((differentiableAt_const (((k : ℂ) + 1)⁻¹)).sub
      (((differentiableAt_id (x := w)).add (differentiableAt_const (k : ℂ))).inv hwk)).differentiableWithinAt
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball z r →
      ‖weierstrassDigammaTerm w k‖ ≤ (‖z - 1‖ + r) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + r))) := by
    intro k w hw
    have h1 := norm_weierstrassDigammaTerm_le hr (hU_re w hw).le k
    have h2 := hU_bound w hw
    have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + r) := by positivity
    calc ‖weierstrassDigammaTerm w k‖
        ≤ ‖w - 1‖ / (((k : ℝ) + 1) * ((k : ℝ) + r)) := h1
      _ ≤ (‖z - 1‖ + r) / (((k : ℝ) + 1) * ((k : ℝ) + r)) :=
        div_le_div_of_nonneg_right h2 hden_pos.le
      _ = (‖z - 1‖ + r) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + r))) := by ring
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, weierstrassDigammaTerm w k)
      (Metric.ball z r) :=
    differentiableOn_tsum_of_summable_norm hu hf hU_open hF_le
  have hdiff_at : DifferentiableAt ℂ weierstrassDigamma z := by
    unfold weierstrassDigamma
    exact (differentiableAt_const _).add (htsum_diff.differentiableAt (hU_open.mem_nhds (Metric.mem_ball_self hr)))
  exact hdiff_at.differentiableWithinAt

/-- **Real-Axis Identification (`digamma (x : ℂ) = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ)`):** -/
theorem digamma_ofReal_eq_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    digamma (x : ℂ) = ((_root_.deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hG_real_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hG_real_ne : Real.Gamma x ≠ 0 := hG_real_pos.ne'
  have hG_c_ne : Complex.Gamma (x : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr hG_real_ne
  have hd_real : HasDerivAt Real.Gamma (_root_.deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
  have hd_lift : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ))
      ((_root_.deriv Real.Gamma x : ℝ) : ℂ) x := by
    have hfun : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) := by
      ext t; exact Complex.Gamma_ofReal t
    rw [hfun]
    exact hd_real.ofReal_comp
  have hd_comp : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ))
      (_root_.deriv Complex.Gamma (x : ℂ)) x := by
    have h := (differentiableAt_Gamma_of_ne_zero hG_c_ne).hasDerivAt.comp_ofReal
    exact h
  have hderiv_eq : _root_.deriv Complex.Gamma (x : ℂ) = ((_root_.deriv Real.Gamma x : ℝ) : ℂ) :=
    hd_comp.unique hd_lift
  have hlog_deriv : _root_.deriv (Real.log ∘ Real.Gamma) x = _root_.deriv Real.Gamma x / Real.Gamma x := by
    have hd_log := hd_real.log hG_real_ne
    exact hd_log.deriv
  unfold digamma
  rw [hderiv_eq, Complex.Gamma_ofReal, hlog_deriv, Complex.ofReal_div]

/-- **Unconditional Weierstrass Series on the Real Interval `(0, 1]` via Convexity of `log ∘ Γ`:** -/
theorem digamma_eq_weierstrassDigamma_of_real_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    digamma (x : ℂ) = weierstrassDigamma (x : ℂ) := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    ((Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).log
      (Real.Gamma_pos_of_pos ht).ne')
  -- Monotonicity of `deriv f` on `(0, ∞)` via convexity slopes:
  have hmono : ∀ a b : ℝ, 0 < a → a < b → _root_.deriv f a ≤ _root_.deriv f b := by
    intro a b ha hab
    have h1 := hc.deriv_le_slope (mem_Ioi.mpr ha) (mem_Ioi.mpr (lt_trans ha hab)) hab (hder a ha)
    have h2 := hc.slope_le_deriv (mem_Ioi.mpr ha) (mem_Ioi.mpr (lt_trans ha hab)) hab (hder b (lt_trans ha hab))
    exact le_trans h1 h2
  -- Show `deriv f (x + n) - deriv f (n + 1) → 0` as `n → ∞` by squeeze:
  have hdiff_tend : Tendsto (fun n : ℕ => _root_.deriv f (x + (n : ℝ)) - _root_.deriv f ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have hneg_inv : Tendsto (fun n : ℕ => -((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_inv tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : _root_.deriv f (n : ℝ) ≤ _root_.deriv f (x + (n : ℝ)) :=
        hmono (n : ℝ) (x + (n : ℝ)) hn_pos (by linarith)
      -- Use `digamma (n + 1) = digamma n + n⁻¹`:
      have hstep : _root_.deriv f ((n : ℝ) + 1) = _root_.deriv f (n : ℝ) + (n : ℝ)⁻¹ := by
        have h1 := Complex.digamma_apply_add_one (n : ℂ) (fun m => by
          intro h; have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m])
        rw [← digamma_eq_complex_digamma, ← digamma_eq_complex_digamma,
            show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            digamma_ofReal_eq_deriv_log_Gamma (by linarith),
            show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
            digamma_ofReal_eq_deriv_log_Gamma hn_pos] at h1
        have hre := congrArg Complex.re h1
        simpa [f] using hre
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hxn_pos : (0 : ℝ) < x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · have : (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 := by ring
        rw [this, sub_self]
      · have hle := hmono (x + (n : ℝ)) ((n : ℝ) + 1) hxn_pos (by linarith)
        linarith
  -- Relate `deriv f (x + n) - deriv f (n + 1)` to the `n`-th partial sum of `weierstrassDigammaTerm (x : ℂ)`:
  have hpartial : ∀ n : ℕ,
      ((_root_.deriv f (x + (n : ℝ)) - _root_.deriv f ((n : ℝ) + 1) : ℝ) : ℂ) =
        digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ) -
          ∑ k ∈ Finset.range n, weierstrassDigammaTerm (x : ℂ) k := by
    intro n
    have hx_ne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm => by
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1_ne : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm => by
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxn := Complex.digamma_apply_add_nat hx_ne n
    have h1n := Complex.digamma_apply_add_nat h1_ne n
    rw [Complex.digamma_one] at h1n
    rw [← digamma_eq_complex_digamma, ← digamma_eq_complex_digamma] at hxn
    rw [← digamma_eq_complex_digamma] at h1n
    have hcast1 : (x : ℂ) + (n : ℂ) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hcast2 : (1 : ℂ) + (n : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast1, digamma_ofReal_eq_deriv_log_Gamma (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hxn
    rw [hcast2, digamma_ofReal_eq_deriv_log_Gamma (by linarith [Nat.cast_nonneg (α := ℝ) n])] at h1n
    have hsub := congrArg₂ (· - ·) hxn h1n
    rw [← Complex.ofReal_sub] at hsub
    rw [hsub]
    unfold weierstrassDigammaTerm
    rw [Finset.sum_sub_distrib]
    have hcomm : ∑ k ∈ Finset.range n, ((1 : ℂ) + (k : ℂ))⁻¹ =
        ∑ k ∈ Finset.range n, ((k : ℂ) + 1)⁻¹ :=
      Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hcomm]
    ring
  have hsum_tend :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, weierstrassDigammaTerm (x : ℂ) k)
        atTop (𝓝 (digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ))) := by
    have h0 : Tendsto (fun n : ℕ =>
        ((_root_.deriv f (x + (n : ℝ)) - _root_.deriv f ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hdiff_tend
    have h1 := tendsto_const_nhds (x := digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ)).sub h0
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [hpartial n]
    ring
  have htsum_tend :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, weierstrassDigammaTerm (x : ℂ) k)
        atTop (𝓝 (∑' k : ℕ, weierstrassDigammaTerm (x : ℂ) k)) :=
    (summable_weierstrassDigammaTerm (by simpa using hx0)).hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique hsum_tend htsum_tend
  unfold weierstrassDigamma
  linear_combination heq

/-- **Unconditional Weierstrass Series for Complex Digamma on `{s : ℂ | 0 < s.re}`:**
Lifts `digamma_eq_weierstrassDigamma_of_real_Ioc` from `(0, 1]` to the entire open
right half-plane `{s : ℂ | 0 < s.re}` via the Complex Identity Theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`). -/
theorem digamma_eq_weierstrassDigamma {s : ℂ} (hs : 0 < s.re) :
    digamma s = weierstrassDigamma s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      have hy' : 0 < y.re := hy
      rw [hb1]; simpa using hy'
    · have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      have h1 : 0 < a * x.re := mul_pos ha_pos hx'
      have h2 : 0 ≤ b * y.re := mul_nonneg hb (le_of_lt hy')
      linarith
  have hd_dig : DifferentiableOn ℂ digamma U := by
    intro w hw
    have hG_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    have hd_on : DifferentiableOn ℂ Complex.Gamma U := fun z hz =>
      (differentiableAt_Gamma_of_ne_zero (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt
    unfold digamma
    exact ((hd_on.deriv hU_open).differentiableAt (hU_open.mem_nhds hw) |>.div
      (differentiableAt_Gamma_of_ne_zero hG_ne) hG_ne).differentiableWithinAt
  have ha1 : AnalyticOnNhd ℂ digamma U := hd_dig.analyticOnNhd hU_open
  have ha2 : AnalyticOnNhd ℂ weierstrassDigamma U :=
    differentiableOn_weierstrassDigamma.analyticOnNhd hU_open
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ U := by change 0 < ((1 / 2 : ℝ) : ℂ).re; simp
  have hfreq : ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), digamma w = weierstrassDigamma w := by
    let seq : ℕ → ℂ := fun m => ((1 / 2 + 1 / ((m : ℝ) + 3) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hreal : Tendsto (fun m : ℕ => (1 / 2 : ℝ) + 1 / ((m : ℝ) + 3)) atTop (𝓝 (1 / 2 : ℝ)) := by
          have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 3)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
          simpa only [add_zero] using tendsto_const_nhds.add h0
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      · refine Filter.Eventually.of_forall fun m => ?_
        simp only [mem_compl_iff, mem_singleton_iff, seq]
        intro heq
        have hre : (1 / 2 : ℝ) + 1 / ((m : ℝ) + 3) = 1 / 2 := Complex.ofReal_injective heq
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 3) := by positivity
        linarith
    refine (hseq_tend.frequently ?_)
    refine Filter.Frequently.of_forall fun m => ?_
    refine digamma_eq_weierstrassDigamma_of_real_Ioc ?_ ?_
    · positivity
    · have : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
  exact ha1.eqOn_of_preconnected_of_frequently_eq ha2 hU_conn hhalf_mem hfreq hs

end GeometricSingularityLoop
