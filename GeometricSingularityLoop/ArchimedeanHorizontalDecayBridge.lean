module

public import GeometricSingularityLoop.DigammaWeierstrassSeries

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Comparison Series Constant for the Digamma Linear Growth Bound (`Re(s) ≥ a > 0`):** -/
noncomputable def digammaLinearBoundConst (a : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + a))

/-- **Non-Negativity of `digammaLinearBoundConst a` for `0 < a`:** -/
theorem digammaLinearBoundConst_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ digammaLinearBoundConst a := by
  unfold digammaLinearBoundConst
  exact tsum_nonneg fun k => by positivity

/-- **Unconditional Linear Growth Bound on `digamma` in Every Half-Plane `Re(s) ≥ a > 0`:**
Follows directly from the unconditional Complex Weierstrass series
`digamma_eq_weierstrassDigamma` (Module 125). -/
theorem norm_digamma_le_of_re_ge {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖digamma s‖ ≤ |Real.eulerMascheroniConstant| + digammaLinearBoundConst a * ‖s - 1‖ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
  rw [digamma_eq_weierstrassDigamma hs0]
  unfold weierstrassDigamma
  have h1 : ‖-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, weierstrassDigammaTerm s k‖ ≤
      ‖-(Real.eulerMascheroniConstant : ℂ)‖ + ‖∑' k : ℕ, weierstrassDigammaTerm s k‖ :=
    norm_add_le _ _
  have hγ : ‖-(Real.eulerMascheroniConstant : ℂ)‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have htsum_le : ‖∑' k : ℕ, weierstrassDigammaTerm s k‖ ≤
      digammaLinearBoundConst a * ‖s - 1‖ := by
    have hnorm_sum : Summable (fun k : ℕ => ‖weierstrassDigammaTerm s k‖) :=
      (summable_weierstrassDigammaTerm hs0).norm
    have hdom_sum : Summable (fun k : ℕ => ‖s - 1‖ * (1 / (((k : ℝ) + 1) * ((k : ℝ) + a)))) :=
      (summable_inv_mul_add_pos ha).mul_left ‖s - 1‖
    calc ‖∑' k : ℕ, weierstrassDigammaTerm s k‖
        ≤ ∑' k : ℕ, ‖weierstrassDigammaTerm s k‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖s - 1‖ * (1 / (((k : ℝ) + 1) * ((k : ℝ) + a))) := by
          refine hnorm_sum.tsum_le_tsum (fun k => ?_) hdom_sum
          rw [mul_one_div]
          exact norm_weierstrassDigammaTerm_le ha hs k
      _ = ‖s - 1‖ * digammaLinearBoundConst a := by
          unfold digammaLinearBoundConst
          exact tsum_mul_left
      _ = digammaLinearBoundConst a * ‖s - 1‖ := mul_comm _ _
  linarith

/-- **Affine Growth Constant for `gammaRLogDeriv` on `{s : ℂ | a ≤ s.re}`:** -/
noncomputable def gammaRLogDerivBoundConst (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |Real.log Real.pi| +
    (1 / 2 : ℝ) * |Real.eulerMascheroniConstant| +
    (1 / 2 : ℝ) * digammaLinearBoundConst (a / 2)

/-- **Non-Negativity of `gammaRLogDerivBoundConst a` for `0 < a`:** -/
theorem gammaRLogDerivBoundConst_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ gammaRLogDerivBoundConst a := by
  unfold gammaRLogDerivBoundConst
  have h0 : 0 ≤ digammaLinearBoundConst (a / 2) := digammaLinearBoundConst_nonneg (by linarith)
  positivity

/-- **Unconditional Affine Growth Bound on `gammaRLogDeriv s` in Every Half-Plane `Re(s) ≥ a > 0`:** -/
theorem norm_gammaRLogDeriv_le_of_re_ge {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖gammaRLogDeriv s‖ ≤ gammaRLogDerivBoundConst a * (1 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  rw [gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG]
  have ha2 : 0 < a / 2 := by linarith
  have hs2 : a / 2 ≤ (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  have hdig := norm_digamma_le_of_re_ge ha2 hs2
  have hs2_sub : ‖s / 2 - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s / 2 - 1‖ ≤ ‖s / 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ / 2 + 1 := by simp
      _ ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  have hdig_c_nn : 0 ≤ digammaLinearBoundConst (a / 2) := digammaLinearBoundConst_nonneg ha2
  have hterm1 : ‖-((Real.log Real.pi / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) * |Real.log Real.pi| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hterm2 : ‖(1 / 2 : ℂ) * digamma (s / 2)‖ = (1 / 2 : ℝ) * ‖digamma (s / 2)‖ := by
    rw [norm_mul]
    simp
  have hnorm_nn : 0 ≤ ‖s‖ := norm_nonneg s
  have h1 : ‖-((Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * digamma (s / 2)‖ ≤
      (1 / 2 : ℝ) * |Real.log Real.pi| + (1 / 2 : ℝ) * ‖digamma (s / 2)‖ := by
    calc ‖-((Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * digamma (s / 2)‖
        ≤ ‖-((Real.log Real.pi / 2 : ℝ) : ℂ)‖ + ‖(1 / 2 : ℂ) * digamma (s / 2)‖ :=
          norm_add_le _ _
      _ = (1 / 2 : ℝ) * |Real.log Real.pi| + (1 / 2 : ℝ) * ‖digamma (s / 2)‖ := by
          rw [hterm1, hterm2]
  have h2 : (1 / 2 : ℝ) * |Real.log Real.pi| +
      (1 / 2 : ℝ) * (|Real.eulerMascheroniConstant| + digammaLinearBoundConst (a / 2) * (1 + ‖s‖)) ≤
      gammaRLogDerivBoundConst a * (1 + ‖s‖) := by
    unfold gammaRLogDerivBoundConst
    have hpi_nn : 0 ≤ |Real.log Real.pi| := abs_nonneg _
    have hγ_nn : 0 ≤ |Real.eulerMascheroniConstant| := abs_nonneg _
    nlinarith
  have h3 : (1 / 2 : ℝ) * ‖digamma (s / 2)‖ ≤
      (1 / 2 : ℝ) * (|Real.eulerMascheroniConstant| + digammaLinearBoundConst (a / 2) * (1 + ‖s‖)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs2_sub hdig_c_nn]
  linarith

/-- **Non-Vanishing of `Complex.Gammaℝ` Off the Real Axis (`w.im ≠ 0`):** -/
theorem Gammaℝ_ne_zero_of_im_ne_zero {w : ℂ} (him : w.im ≠ 0) :
    Complex.Gammaℝ w ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  apply mul_ne_zero
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  · refine Complex.Gamma_ne_zero fun m => ?_
    intro hEq
    have h := congrArg Complex.im hEq
    simp at h
    exact him h

/-- **Explicit Linear-Growth Constant for the Symmetric Gamma Pair on the Shift Strip:** -/
noncomputable def gammaRShiftPairConst : ℝ :=
  1 + 6 * gammaRLogDerivBoundConst (1 / 2)

/-- **Non-Negativity of `gammaRShiftPairConst`:** -/
theorem gammaRShiftPairConst_nonneg : 0 ≤ gammaRShiftPairConst := by
  unfold gammaRShiftPairConst
  have h := gammaRLogDerivBoundConst_nonneg (a := 1 / 2) (by norm_num)
  linarith

/-- **Unconditional Linear Growth Bound on `Γℝ'/Γℝ(x + i T) + Γℝ'/Γℝ(1 - (x + i T))`
Across the Horizontal Shift Segments `x ∈ [1/2, 3/2]`, `|T| ≥ 1`:** -/
theorem norm_gammaRLogDeriv_pair_le_on_shift_horiz
    {x T : ℝ} (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 3 / 2) (hT : 1 ≤ |T|) :
    ‖gammaRLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I) +
        gammaRLogDeriv (1 - ((x : ℂ) + (T : ℝ) * Complex.I))‖ ≤
      gammaRShiftPairConst * (1 + |T|) := by
  set s : ℂ := (x : ℂ) + (T : ℝ) * Complex.I
  have hT_ne : T ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hT
    linarith
  have hs1 : s ≠ 1 := by
    intro h0
    have := congrArg Complex.im h0
    simp [s] at this
    exact hT_ne this
  have h1s_im : (1 - s).im ≠ 0 := by
    simp [s, hT_ne]
  have hG1 : Complex.Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero h1s_im
  rw [gammaRLogDeriv_one_sub_pole_extract hs1 hG1]
  have hs_re : (1 / 2 : ℝ) ≤ s.re := by simp [s]; linarith
  have h3s_re : (1 / 2 : ℝ) ≤ (3 - s).re := by simp [s]; linarith
  have hb1 := norm_gammaRLogDeriv_le_of_re_ge (a := 1 / 2) (by norm_num) hs_re
  have hb2 := norm_gammaRLogDeriv_le_of_re_ge (a := 1 / 2) (by norm_num) h3s_re
  have hs_norm : ‖s‖ ≤ 3 / 2 + |T| := by
    calc ‖s‖ = ‖(x : ℂ) + (T : ℂ) * Complex.I‖ := rfl
      _ ≤ ‖(x : ℂ)‖ + ‖(T : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + |T| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 / 2 + |T| := by
          have : |x| = x := abs_of_nonneg (by linarith)
          linarith
  have h3s_norm : ‖3 - s‖ ≤ 5 / 2 + |T| := by
    have h3s_eq : 3 - s = ((3 - x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
      dsimp [s]; push_cast; ring
    rw [h3s_eq]
    calc ‖((3 - x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((3 - x : ℝ) : ℂ)‖ + ‖((-T : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |3 - x| + |-T| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 5 / 2 + |T| := by
          have h3x : |3 - x| = 3 - x := abs_of_nonneg (by linarith)
          rw [h3x, abs_neg]
          linarith
  have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have h1le : 1 ≤ ‖s - 1‖ := by
      have him_abs : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      have him_eq : (s - 1).im = T := by simp [s]
      rw [him_eq] at him_abs
      linarith
    exact inv_le_one_of_one_le₀ h1le
  have hC_nn : 0 ≤ gammaRLogDerivBoundConst (1 / 2) :=
    gammaRLogDerivBoundConst_nonneg (by norm_num)
  have hT_nn : 0 ≤ |T| := abs_nonneg T
  have htri :
      ‖gammaRLogDeriv s + (gammaRLogDeriv (3 - s) + (s - 1)⁻¹)‖ ≤
        ‖gammaRLogDeriv s‖ + ‖gammaRLogDeriv (3 - s)‖ + ‖(s - 1)⁻¹‖ := by
    calc ‖gammaRLogDeriv s + (gammaRLogDeriv (3 - s) + (s - 1)⁻¹)‖
        ≤ ‖gammaRLogDeriv s‖ + ‖gammaRLogDeriv (3 - s) + (s - 1)⁻¹‖ := norm_add_le _ _
      _ ≤ ‖gammaRLogDeriv s‖ + (‖gammaRLogDeriv (3 - s)‖ + ‖(s - 1)⁻¹‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖gammaRLogDeriv s‖ + ‖gammaRLogDeriv (3 - s)‖ + ‖(s - 1)⁻¹‖ := by ring
  unfold gammaRShiftPairConst
  nlinarith

/-- **Explicit `O(T⁻²)` Bound on `shiftHorizontalArchimedeanError 1 T pw` for All `T ≥ 1`:** -/
theorem norm_shiftHorizontalArchimedeanError_le
    (pw : PaleyWienerTestFunction) {T : ℝ} (hT : 1 ≤ T) :
    ‖shiftHorizontalArchimedeanError 1 T pw‖ ≤
      ((2 * Real.pi)⁻¹ * (4 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3)) *
        T⁻¹ ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hbound_signed : ∀ (sT : ℝ), |sT| = T →
      ‖∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
          (gammaRLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I) +
            gammaRLogDeriv (1 - ((x : ℂ) + (sT : ℝ) * Complex.I))) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral ((x : ℂ) + (sT : ℝ) * Complex.I))‖ ≤
        (2 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3) * T⁻¹ ^ 2 := by
    intro sT hsT
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 / 2 : ℝ)) (b := (1 / 2 + 1 : ℝ))
      (C := (2 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3) * T⁻¹ ^ 2)
      (f := fun x : ℝ =>
        (gammaRLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I) +
          gammaRLogDeriv (1 - ((x : ℂ) + (sT : ℝ) * Complex.I))) *
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral ((x : ℂ) + (sT : ℝ) * Complex.I)))
      (fun x hx => by
        have hx_icc : x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
          rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2 + 1)] at hx
          exact ⟨le_of_lt hx.1, by linarith [hx.2]⟩
        have hpair := norm_gammaRLogDeriv_pair_le_on_shift_horiz
          hx_icc.1 hx_icc.2 (by rw [hsT]; exact hT)
        have hpair_T :
            ‖gammaRLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I) +
                gammaRLogDeriv (1 - ((x : ℂ) + (sT : ℝ) * Complex.I))‖ ≤
              (2 * gammaRShiftPairConst) * T := by
          rw [hsT] at hpair
          have hC_nn := gammaRShiftPairConst_nonneg
          nlinarith
        have hre : |((x : ℂ) + (sT : ℝ) * Complex.I).re - 1 / 2| ≤ 1 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          rw [abs_le]
          constructor <;> linarith [hx_icc.1, hx_icc.2]
        have him : |((x : ℂ) + (sT : ℝ) * Complex.I).im| = T := by
          simpa using hsT
        have hpw := norm_loopMellinFourierTransform_horizontal_decay
          pw.reflect hT_pos hre him 3
        rw [norm_mul]
        calc ‖gammaRLogDeriv ((x : ℂ) + (sT : ℝ) * Complex.I) +
                gammaRLogDeriv (1 - ((x : ℂ) + (sT : ℝ) * Complex.I))‖ *
              ‖loopMellinFourierTransform pw.reflect.f
                (criticalStripToSpectral ((x : ℂ) + (sT : ℝ) * Complex.I))‖
            ≤ ((2 * gammaRShiftPairConst) * T) *
                (pw.reflect.stripDecayConst 1 3 * T⁻¹ ^ 3) := by
              exact mul_le_mul hpair_T hpw (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) gammaRShiftPairConst_nonneg) hT_pos.le)
          _ = (2 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3) * T⁻¹ ^ 2 := by
              have hT_ne : T ≠ 0 := ne_of_gt hT_pos
              field_simp [hT_ne])
    have hlen : |(1 / 2 + 1 : ℝ) - 1 / 2| = 1 := by norm_num
    simpa [hlen] using hnorm_int
  have hbot := hbound_signed (-T) (by rw [abs_neg, abs_of_pos hT_pos])
  have htop := hbound_signed T (abs_of_pos hT_pos)
  unfold shiftHorizontalArchimedeanError
  rw [norm_mul, norm_inv]
  have hpref : ‖2 * (Real.pi : ℂ) * Complex.I‖⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hpref]
  have hsub := norm_sub_le
    (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
      (gammaRLogDeriv ((x : ℂ) + (-T : ℝ) * Complex.I) +
        gammaRLogDeriv (1 - ((x : ℂ) + (-T : ℝ) * Complex.I))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral ((x : ℂ) + (-T : ℝ) * Complex.I)))
    (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
      (gammaRLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I) +
        gammaRLogDeriv (1 - ((x : ℂ) + (T : ℝ) * Complex.I))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral ((x : ℂ) + (T : ℝ) * Complex.I)))
  have hsum :
      ‖(∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
          (gammaRLogDeriv ((x : ℂ) + (-T : ℝ) * Complex.I) +
            gammaRLogDeriv (1 - ((x : ℂ) + (-T : ℝ) * Complex.I))) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral ((x : ℂ) + (-T : ℝ) * Complex.I))) -
        (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
          (gammaRLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I) +
            gammaRLogDeriv (1 - ((x : ℂ) + (T : ℝ) * Complex.I))) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral ((x : ℂ) + (T : ℝ) * Complex.I)))‖ ≤
        (4 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3) * T⁻¹ ^ 2 := by
    linarith
  have hpi_inv_nn : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
            (gammaRLogDeriv ((x : ℂ) + (-T : ℝ) * Complex.I) +
              gammaRLogDeriv (1 - ((x : ℂ) + (-T : ℝ) * Complex.I))) *
            loopMellinFourierTransform pw.reflect.f
              (criticalStripToSpectral ((x : ℂ) + (-T : ℝ) * Complex.I))) -
          (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + 1),
            (gammaRLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I) +
              gammaRLogDeriv (1 - ((x : ℂ) + (T : ℝ) * Complex.I))) *
            loopMellinFourierTransform pw.reflect.f
              (criticalStripToSpectral ((x : ℂ) + (T : ℝ) * Complex.I)))‖
      ≤ (2 * Real.pi)⁻¹ *
          ((4 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3) * T⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hpi_inv_nn
    _ = ((2 * Real.pi)⁻¹ * (4 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3)) *
          T⁻¹ ^ 2 := by ring

/-- **Unconditional Horizontal Archimedean Shift Decay (`shiftHorizontalArchimedeanError 1 T pw → 0`):**
Permanently discharges `AsymptoticGuinandWeilBridge.h_shift_horiz_zero` with zero extra
analytic hypotheses for every `pw : PaleyWienerTestFunction`. -/
theorem tendsto_shiftHorizontalArchimedeanError_zero
    (pw : PaleyWienerTestFunction) :
    Tendsto (fun T : ℝ => shiftHorizontalArchimedeanError 1 T pw) atTop (𝓝 0) := by
  let M : ℝ := (2 * Real.pi)⁻¹ * (4 * gammaRShiftPairConst * pw.reflect.stripDecayConst 1 3)
  have hlim : Tendsto (fun T : ℝ => M * T⁻¹ ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsq : Tendsto (fun T : ℝ => T⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      hinv.pow 2
    simpa using hsq.const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact norm_shiftHorizontalArchimedeanError_le pw hT

/-- **Sequential Horizontal Archimedean Shift Decay Along Any Divergent Height Sequence `T_k → ∞`:** -/
theorem tendsto_shiftHorizontalArchimedeanError_zero_comp
    (pw : PaleyWienerTestFunction) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun k : ℕ => shiftHorizontalArchimedeanError 1 (u k) pw) atTop (𝓝 0) :=
  (tendsto_shiftHorizontalArchimedeanError_zero pw).comp hu

end GeometricSingularityLoop
