module

public import GeometricSingularityLoop.TitchmarshLogDerivLemmaAlpha

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Order-1 Euler–Maclaurin Elementary Term for `(s - 1) * ζ(s)`:**
`T_n(s) = -(s - 1) * (n + 2)^(-s) + (n + 1)^(1 - s) - (n + 2)^(1 - s)`.
Entire in `s : ℂ` for every `n : ℕ`. -/
noncomputable def eulerMaclaurinTerm (s : ℂ) (n : ℕ) : ℂ :=
  -(s - 1) * (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s) +
    (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
    (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)

/-- **Derivative of `x ↦ (x : ℂ) ^ c` for Real `x > 0`:** -/
theorem hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hev : (fun t : ℝ => (t : ℂ) ^ c) =ᶠ[𝓝 x]
      fun t : ℝ => Complex.exp (c * ((Real.log t : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht_pos : 0 < t := ht
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        Complex.ofReal_log ht_pos.le, mul_comm]
  have hd_log : HasDerivAt (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hd_mul : HasDerivAt (fun t : ℝ => c * ((Real.log t : ℝ) : ℂ)) (c * ((x⁻¹ : ℝ) : ℂ)) x :=
    hd_log.const_mul c
  have hd_exp := hd_mul.cexp
  have hval :
      Complex.exp (c * ((Real.log x : ℝ) : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ)) =
        c * (x : ℂ) ^ (c - 1) := by
    have h1 : Complex.exp (c * ((Real.log x : ℝ) : ℂ)) = (x : ℂ) ^ c := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          Complex.ofReal_log hx.le, mul_comm]
    have h2 : (x : ℂ) ^ (c - 1) = (x : ℂ) ^ c * ((x⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one,
          div_eq_mul_inv, Complex.ofReal_inv]
    rw [h1, h2]
    ring
  rw [hval] at hd_exp
  exact hd_exp.congr_of_eventuallyEq hev

/-- **Exact Integral Representation of `eulerMaclaurinTerm s n` via FTC on `[n + 1, n + 2]`:**
`eulerMaclaurinTerm s n = s * (s - 1) * ∫ x in (n + 1)..(n + 2), (x - (n + 1)) * x^(-(s + 1)) dx`. -/
theorem eulerMaclaurinTerm_eq_integral (s : ℂ) (n : ℕ) :
    eulerMaclaurinTerm s n =
      s * (s - 1) *
        ∫ x : ℝ in ((n : ℝ) + 1)..((n : ℝ) + 2),
          (((x - ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  let a : ℝ := (n : ℝ) + 1
  let G : ℝ → ℂ := fun x => (1 - s) * ((x - a : ℝ) : ℂ) * (x : ℂ) ^ (-s) - (x : ℂ) ^ (1 - s)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt G (s * (s - 1) * (((x - a : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hd_lin : HasDerivAt (fun t : ℝ => ((t - a : ℝ) : ℂ)) (1 : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
      simpa using h1.ofReal_comp
    have hd_p1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_pos (-s)
    have hd_p2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_pos (1 - s)
    have hd_prod :
        HasDerivAt (fun t : ℝ => (1 - s) * ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (-s))
          (((1 - s) * 1) * (x : ℂ) ^ (-s) +
            ((1 - s) * ((x - a : ℝ) : ℂ)) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      (hd_lin.const_mul (1 - s)).mul hd_p1
    have hd_sub := hd_prod.sub hd_p2
    have hpow1 : (1 - s - 1 : ℂ) = -s := by ring
    have hpow2 : (-s - 1 : ℂ) = -(s + 1) := by ring
    rw [hpow1, hpow2] at hd_sub
    convert hd_sub using 1
    ring
  have hcont : ContinuousOn
      (fun x : ℝ => s * (s - 1) * (((x - a : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))
      (Set.uIcc a (a + 1)) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hc1 : ContinuousAt (fun t : ℝ => ((t - a : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      (hasDerivAt_ofReal_cpow_const hx_pos (-(s + 1))).continuousAt
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [show ((n : ℝ) + 2) = a + 1 by dsimp [a]; ring]
  change eulerMaclaurinTerm s n =
    s * (s - 1) * ∫ x : ℝ in a..(a + 1), (((x - a : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
  rw [hftc]
  dsimp only [G, eulerMaclaurinTerm, a]
  have hsub1 : (n : ℝ) + 1 + 1 - ((n : ℝ) + 1) = 1 := by ring
  have hsub2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hsub1, hsub2, sub_self]
  simp
  ring

/-- **Uniform Pointwise Norm Bound on `eulerMaclaurinTerm s n` for `0 < a ≤ s.re`:**
`‖eulerMaclaurinTerm s n‖ ≤ ‖s‖ * ‖s - 1‖ * ((n : ℝ) + 1) ^ (-(a + 1))`. -/
theorem norm_eulerMaclaurinTerm_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) (n : ℕ) :
    ‖eulerMaclaurinTerm s n‖ ≤ ‖s‖ * ‖s - 1‖ * ((n : ℝ) + 1) ^ (-(a + 1)) := by
  rw [eulerMaclaurinTerm_eq_integral s n, norm_mul, norm_mul]
  have hint_le :
      ‖∫ x : ℝ in ((n : ℝ) + 1)..((n : ℝ) + 2),
          (((x - ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤
        ((n : ℝ) + 1) ^ (-(a + 1)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ) + 1) (b := (n : ℝ) + 2)
      (C := ((n : ℝ) + 1) ^ (-(a + 1)))
      (f := fun x : ℝ => (((x - ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))
      (fun x hx => by
        rw [Set.uIoc_of_le (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)] at hx
        have hx_pos : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n, hx.1]
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]),
            Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        have hx_ge : (n : ℝ) + 1 ≤ x := le_of_lt hx.1
        have hx_ge1 : (1 : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpow1 : x ^ (-(s.re + 1)) ≤ x ^ (-(a + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        have hpow2 : x ^ (-(a + 1)) ≤ ((n : ℝ) + 1) ^ (-(a + 1)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hn1_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _)
            (Real.rpow_le_rpow hn1_pos.le hx_ge (by linarith))
        have hfac : x - ((n : ℝ) + 1) ≤ 1 := by linarith [hx.2]
        calc (x - ((n : ℝ) + 1)) * x ^ (-(s.re + 1))
            ≤ 1 * ((n : ℝ) + 1) ^ (-(a + 1)) :=
              mul_le_mul hfac (le_trans hpow1 hpow2) (Real.rpow_nonneg hx_pos.le _) zero_le_one
          _ = ((n : ℝ) + 1) ^ (-(a + 1)) := one_mul _)
    have hlen : |((n : ℝ) + 2) - ((n : ℝ) + 1)| = 1 := by
      rw [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, abs_one]
    rw [hlen, mul_one] at hbd
    exact hbd
  calc ‖s‖ * ‖s - 1‖ *
        ‖∫ x : ℝ in ((n : ℝ) + 1)..((n : ℝ) + 2),
            (((x - ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖
      ≤ ‖s‖ * ‖s - 1‖ * ((n : ℝ) + 1) ^ (-(a + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Summability of `n ↦ ((n : ℝ) + 1) ^ (-(a + 1))` for Every `0 < a`:** -/
theorem summable_rpow_neg_add_one {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(a + 1))) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (a + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (a + 1))⁻¹) 1).mpr hbase
  refine hshift.congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

/-- **Euler–Maclaurin Series Representation of `zetaMulSubOne` on `{s : ℂ | 0 < s.re}`:** -/
noncomputable def eulerMaclaurinZetaMulSubOne (s : ℂ) : ℂ :=
  s - ∑' n : ℕ, eulerMaclaurinTerm s n

/-- **Entirety of Each Individual Term `s ↦ eulerMaclaurinTerm s n`:** -/
theorem differentiable_eulerMaclaurinTerm (n : ℕ) :
    Differentiable ℂ (fun s : ℂ => eulerMaclaurinTerm s n) := by
  have hcpow : ∀ (b : ℝ), 0 < b → Differentiable ℂ (fun s : ℂ => (b : ℂ) ^ s) := fun b hb => by
    have heq : (fun s : ℂ => (b : ℂ) ^ s) = fun s => Complex.exp (((Real.log b : ℝ) : ℂ) * s) := by
      ext s
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), Complex.ofReal_log hb.le]
    rw [heq]
    exact Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
  have h1 : Differentiable ℂ (fun s : ℂ => (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)) :=
    (hcpow ((n : ℝ) + 2) (by positivity)).comp differentiable_neg
  have h2 : Differentiable ℂ (fun s : ℂ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) :=
    (hcpow ((n : ℝ) + 1) (by positivity)).comp (differentiable_const (1 : ℂ) |>.sub differentiable_id)
  have h3 : Differentiable ℂ (fun s : ℂ => (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)) :=
    (hcpow ((n : ℝ) + 2) (by positivity)).comp (differentiable_const (1 : ℂ) |>.sub differentiable_id)
  unfold eulerMaclaurinTerm
  exact ((((differentiable_id.sub (differentiable_const (1 : ℂ))).neg).mul h1).add h2).sub h3

/-- **Holomorphicity of `eulerMaclaurinZetaMulSubOne` on `{s : ℂ | 0 < s.re}`:** -/
theorem differentiableOn_eulerMaclaurinZetaMulSubOne :
    DifferentiableOn ℂ eulerMaclaurinZetaMulSubOne {s : ℂ | 0 < s.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  let r : ℝ := z.re / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hU_open : IsOpen (Metric.ball z r) := Metric.isOpen_ball
  have hU_re : ∀ w ∈ Metric.ball z r, r ≤ w.re := fun w hw => by
    have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm (w - z)
    have h := (abs_lt.mp (lt_of_le_of_lt hre_abs hdist)).1
    rw [Complex.sub_re] at h
    dsimp [r] at h ⊢
    linarith
  let M_b : ℝ := (‖z‖ + r) * (‖z - 1‖ + r)
  have hu : Summable (fun n : ℕ => M_b * ((n : ℝ) + 1) ^ (-(r + 1))) :=
    (summable_rpow_neg_add_one hr).mul_left M_b
  have hle : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball z r →
      ‖eulerMaclaurinTerm w n‖ ≤ M_b * ((n : ℝ) + 1) ^ (-(r + 1)) := by
    intro n w hw
    have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw1 : ‖w‖ ≤ ‖z‖ + r := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + r := by linarith
    have hw2 : ‖w - 1‖ ≤ ‖z - 1‖ + r := by
      calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
        _ ≤ ‖z - 1‖ + r := by linarith
    have hprod : ‖w‖ * ‖w - 1‖ ≤ M_b :=
      mul_le_mul hw1 hw2 (norm_nonneg _) (by positivity)
    exact le_trans (norm_eulerMaclaurinTerm_le hr (hU_re w hw) n)
      (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by positivity) _))
  have hdiff_tsum : DifferentiableOn ℂ (fun w => ∑' n : ℕ, eulerMaclaurinTerm w n) (Metric.ball z r) :=
    differentiableOn_tsum_of_summable_norm hu
      (fun n => (differentiable_eulerMaclaurinTerm n).differentiableOn) hU_open hle
  have hd_at : DifferentiableAt ℂ eulerMaclaurinZetaMulSubOne z :=
    differentiableAt_id.sub (hdiff_tsum.differentiableAt (hU_open.mem_nhds (Metric.mem_ball_self hr)))
  exact hd_at.differentiableWithinAt

/-- **Exact Agreement `zetaMulSubOne s = eulerMaclaurinZetaMulSubOne s` on `1 < s.re`:** -/
theorem zetaMulSubOne_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaMulSubOne s = eulerMaclaurinZetaMulSubOne s := by
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hs0 : 0 < s.re := by linarith
  have hsum_T : Summable (eulerMaclaurinTerm s) := by
    have hdom := (summable_rpow_neg_add_one hs0).mul_left (‖s‖ * ‖s - 1‖)
    exact Summable.of_norm_bounded hdom fun n => norm_eulerMaclaurinTerm_le hs0 le_rfl n
  -- Partial sum identity for `∑_{n < N} eulerMaclaurinTerm s n`
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, eulerMaclaurinTerm s n) =
        -(s - 1) * (∑ n ∈ Finset.range N, (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)) +
          (1 - (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold eulerMaclaurinTerm
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      ring
  -- Limit of the Dirichlet tail `∑_{n < N} (n + 2)^(-s) → ζ(s) - 1`
  have hzeta_eq := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum_dir : Summable (fun n : ℕ => (1 : ℂ) / (((n : ℂ) + 1) ^ s)) := by
    have hreal : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re)) := by
      have hbase := Real.summable_nat_rpow_inv.mpr hs
      have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) 1).mpr hbase
      exact hshift.congr fun n => by rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    refine Summable.of_norm_bounded hreal fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le, one_div]
  have htail_sum : Summable (fun n : ℕ => (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)) := by
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℂ) / (((n : ℂ) + 1) ^ s)) 1).mpr hsum_dir
    refine hshift.congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [show (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_neg, one_div]
  have htail_val : (∑' n : ℕ, (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)) = riemannZeta s - 1 := by
    rw [hzeta_eq, hsum_dir.tsum_eq_zero_add]
    have h0 : (1 : ℂ) / ((((0 : ℕ) : ℂ) + 1) ^ s) = 1 := by simp
    rw [h0, add_sub_cancel_left]
    congr 1; ext n
    rw [show (((n + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_neg, one_div]
  -- Limit `(N + 1)^(1 - s) → 0` since `Re(1 - s) = 1 - s.re < 0`
  have hrem_zero : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)‖ = ((N : ℝ) + 1) ^ (1 - s.re) := fun N => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    simp_rw [hnorm]
    have hlim_r : Tendsto (fun x : ℝ => x ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)
      exact h1.congr fun x => by congr 1; ring
    exact hlim_r.comp
      (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  -- Match limits of the partial sums
  have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, eulerMaclaurinTerm s n) atTop
      (𝓝 (∑' n : ℕ, eulerMaclaurinTerm s n)) := hsum_T.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto
      (fun N : ℕ =>
        -(s - 1) * (∑ n ∈ Finset.range N, (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)) +
          (1 - (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)))
      atTop (𝓝 (-(s - 1) * (riemannZeta s - 1) + (1 - 0))) := by
    have hdir_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s))
        atTop (𝓝 (riemannZeta s - 1)) := by
      rw [← htail_val]; exact htail_sum.hasSum.tendsto_sum_nat
    exact (hdir_lim.const_mul (-(s - 1))).add (tendsto_const_nhds.sub hrem_zero)
  have hlim2' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, eulerMaclaurinTerm s n) atTop
      (𝓝 (-(s - 1) * (riemannZeta s - 1) + (1 - 0))) :=
    hlim2.congr fun N => (hpart N).symm
  have htsum_eq : (∑' n : ℕ, eulerMaclaurinTerm s n) = -(s - 1) * (riemannZeta s - 1) + (1 - 0) :=
    tendsto_nhds_unique hlim1 hlim2'
  unfold eulerMaclaurinZetaMulSubOne
  rw [htsum_eq, zetaMulSubOne_of_ne_one hs1]
  ring

/-- **Analytic Continuation of Euler–Maclaurin to the Entire Right Half-Plane `{s : ℂ | 0 < s.re}`:** -/
theorem zetaMulSubOne_eq_eulerMaclaurin_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    zetaMulSubOne s = eulerMaclaurinZetaMulSubOne s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have ha1 : AnalyticOnNhd ℂ zetaMulSubOne U :=
    differentiable_zetaMulSubOne.differentiableOn.mono (subset_univ U) |>.analyticOnNhd hU_open
  have ha2 : AnalyticOnNhd ℂ eulerMaclaurinZetaMulSubOne U :=
    differentiableOn_eulerMaclaurinZetaMulSubOne.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (0 : ℝ) < (2 : ℂ).re; simp
  have hev : zetaMulSubOne =ᶠ[𝓝 (2 : ℂ)] eulerMaclaurinZetaMulSubOne := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact zetaMulSubOne_eq_eulerMaclaurin_of_one_lt_re hw
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hU_conn h2_mem hev hs

/-- **Unconditional Quadratic Growth Bound on `zetaMulSubOne` in Every Half-Plane `Re(s) ≥ a > 0`:** -/
theorem norm_zetaMulSubOne_le_of_re_ge {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖zetaMulSubOne s‖ ≤
      ‖s‖ + ‖s‖ * ‖s - 1‖ * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(a + 1))) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
  rw [zetaMulSubOne_eq_eulerMaclaurin_of_re_pos hs0]
  unfold eulerMaclaurinZetaMulSubOne
  have hdom : Summable (fun n : ℕ => (‖s‖ * ‖s - 1‖) * ((n : ℝ) + 1) ^ (-(a + 1))) :=
    (summable_rpow_neg_add_one ha).mul_left (‖s‖ * ‖s - 1‖)
  have hsum_T : Summable (eulerMaclaurinTerm s) :=
    Summable.of_norm_bounded hdom fun n => norm_eulerMaclaurinTerm_le ha hs n
  have htsum_le : ‖∑' n : ℕ, eulerMaclaurinTerm s n‖ ≤
      ‖s‖ * ‖s - 1‖ * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(a + 1))) := by
    calc ‖∑' n : ℕ, eulerMaclaurinTerm s n‖
        ≤ ∑' n : ℕ, ‖eulerMaclaurinTerm s n‖ := norm_tsum_le_tsum_norm hsum_T.norm
      _ ≤ ∑' n : ℕ, (‖s‖ * ‖s - 1‖) * ((n : ℝ) + 1) ^ (-(a + 1)) :=
          hsum_T.norm.tsum_le_tsum (fun n => norm_eulerMaclaurinTerm_le ha hs n) hdom
      _ = ‖s‖ * ‖s - 1‖ * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(a + 1))) := tsum_mul_left
  calc ‖s - ∑' n : ℕ, eulerMaclaurinTerm s n‖
      ≤ ‖s‖ + ‖∑' n : ℕ, eulerMaclaurinTerm s n‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(a + 1))) := by linarith

/-- **Explicit Unconditional Quadratic Vertical Growth Bound on the Strip `1 / 20 ≤ Re(s) ≤ 4`:**
Provides the exact polynomial growth estimate on `Metric.closedBall (2 + i T) (39 / 20)`
needed to discharge the ENTIRE Guinand–Weil Explicit Formula unconditionally in Module 138! -/
theorem exists_unconditional_quadratic_growth_rightStrip :
    ∃ C_em : ℝ, 1 ≤ C_em ∧
      ∀ s : ℂ, (1 / 20 : ℝ) ≤ s.re → s.re ≤ 4 →
        ‖zetaMulSubOne s‖ ≤ C_em * (1 + |s.im|) ^ 2 := by
  let S_a : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-((1 / 20 : ℝ) + 1))
  have hS_nn : 0 ≤ S_a := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  let C_em : ℝ := 4 + 16 * S_a
  refine ⟨C_em, by dsimp [C_em]; linarith, fun s hlo hhi => ?_⟩
  have hbd := norm_zetaMulSubOne_le_of_re_ge (a := 1 / 20) (by norm_num) hlo
  have hs_norm : ‖s‖ ≤ 4 * (1 + |s.im|) := by
    have hre_abs : |s.re| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have htri : ‖s‖ ≤ |s.re| + |s.im| := by
      have heq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
      calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [← heq]
        _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_nonneg s.im]
  have hs1_norm : ‖s - 1‖ ≤ 4 * (1 + |s.im|) := by
    have hre_abs : |s.re - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have htri : ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by
      have heq : s - 1 = ((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      calc ‖s - 1‖ = ‖((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [heq]
        _ ≤ ‖((s.re - 1 : ℝ) : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re - 1| + |s.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_nonneg s.im]
  have h1_le : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hlin_sq : 1 + |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith
  have hprod : ‖s‖ * ‖s - 1‖ ≤ 16 * (1 + |s.im|) ^ 2 := by
    calc ‖s‖ * ‖s - 1‖
        ≤ (4 * (1 + |s.im|)) * (4 * (1 + |s.im|)) :=
          mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
      _ = 16 * (1 + |s.im|) ^ 2 := by ring
  calc ‖zetaMulSubOne s‖
      ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * S_a := hbd
    _ ≤ 4 * (1 + |s.im|) ^ 2 + (16 * (1 + |s.im|) ^ 2) * S_a :=
        add_le_add (by nlinarith) (mul_le_mul_of_nonneg_right hprod hS_nn)
    _ = C_em * (1 + |s.im|) ^ 2 := by dsimp [C_em]; ring

end GeometricSingularityLoop
