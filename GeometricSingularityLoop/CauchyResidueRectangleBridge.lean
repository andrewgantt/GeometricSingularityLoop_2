module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import GeometricSingularityLoop.PaleyWienerContourToRH

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Interior Membership Predicate for `GuinandWeilBox`:** -/
def GuinandWeilBox.memInterior (box : GuinandWeilBox) (w : ℂ) : Prop :=
  box.leftRe < w.re ∧ w.re < box.rightRe ∧ -box.T < w.im ∧ w.im < box.T

/-- **Boundary Membership Predicate for `GuinandWeilBox` (Union of the 4 Edges):** -/
def GuinandWeilBox.memBoundary (box : GuinandWeilBox) (s : ℂ) : Prop :=
  (s.re ∈ Icc box.leftRe box.rightRe ∧ (s.im = -box.T ∨ s.im = box.T)) ∨
    ((s.re = box.leftRe ∨ s.re = box.rightRe) ∧ s.im ∈ Icc (-box.T) box.T)

/-- Any interior point of `box` is distinct from every boundary point of `box`. -/
theorem GuinandWeilBox.ne_of_memInterior_memBoundary
    {box : GuinandWeilBox} {w s : ℂ}
    (hw : box.memInterior w) (hs : box.memBoundary s) : s ≠ w := by
  intro heq
  subst heq
  rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · linarith [hw.2.2.1]
  · linarith [hw.2.2.2]
  · linarith [hw.1]
  · linarith [hw.2.1]

/-- **Explicit Elementary Antiderivative Along Horizontal Lines `s = x + i y` (`y ≠ w.im`):**
`F_h(x) = (1/2) log((x - w.re)² + (y - w.im)²) - I * arctan((x - w.re) / (y - w.im))`. -/
noncomputable def horizPolePrim (w : ℂ) (y x : ℝ) : ℂ :=
  ((Real.log ((x - w.re) ^ 2 + (y - w.im) ^ 2) / 2 : ℝ) : ℂ) -
    ((Real.arctan ((x - w.re) / (y - w.im)) : ℝ) : ℂ) * Complex.I

/-- **Explicit Elementary Antiderivative Along Vertical Lines `s = x + i y` (`x ≠ w.re`):**
`F_v(y) = (1/2) log((x - w.re)² + (y - w.im)²) + I * arctan((y - w.im) / (x - w.re))`. -/
noncomputable def vertPolePrim (w : ℂ) (x y : ℝ) : ℂ :=
  ((Real.log ((x - w.re) ^ 2 + (y - w.im) ^ 2) / 2 : ℝ) : ℂ) +
    ((Real.arctan ((y - w.im) / (x - w.re)) : ℝ) : ℂ) * Complex.I

/-- Derivative of `horizPolePrim w y` equals `((x + y * I) - w)⁻¹` whenever `y ≠ w.im`. -/
theorem hasDerivAt_horizPolePrim (w : ℂ) {y : ℝ} (hy : y ≠ w.im) (x : ℝ) :
    HasDerivAt (horizPolePrim w y) (((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) x := by
  set a : ℝ := x - w.re
  set b : ℝ := y - w.im
  have hb : b ≠ 0 := sub_ne_zero.mpr hy
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hden_ne : a ^ 2 + b ^ 2 ≠ 0 := hden.ne'
  have hd_lin : HasDerivAt (fun t : ℝ => t - w.re) 1 x := (hasDerivAt_id x).sub_const w.re
  have hd_sq : HasDerivAt (fun t : ℝ => (t - w.re) ^ 2 + b ^ 2) (2 * a) x := by
    have h1 := (hd_lin.pow 2).add_const (b ^ 2)
    simpa [a] using h1
  have hd_log :
      HasDerivAt (fun t : ℝ => Real.log ((t - w.re) ^ 2 + b ^ 2) / 2)
        (a / (a ^ 2 + b ^ 2)) x := by
    have h1 := (hd_sq.log hden_ne).div_const 2
    convert h1 using 1
    field_simp [hden_ne]
    ring
  have hd_div : HasDerivAt (fun t : ℝ => (t - w.re) / b) (1 / b) x :=
    hd_lin.div_const b
  have hd_atan :
      HasDerivAt (fun t : ℝ => Real.arctan ((t - w.re) / b))
        (b / (a ^ 2 + b ^ 2)) x := by
    have h1 := (Real.hasDerivAt_arctan (a / b)).comp x hd_div
    have hval : 1 / (1 + (a / b) ^ 2) * (1 / b) = b / (a ^ 2 + b ^ 2) := by
      have hpos : 0 < 1 + (a / b) ^ 2 := by positivity
      field_simp [hb, hden_ne, hpos.ne']
      ring
    rw [hval] at h1
    exact h1
  have hcomb :
      HasDerivAt (horizPolePrim w y)
        (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) x := by
    unfold horizPolePrim
    exact hd_log.ofReal_comp.sub (hd_atan.ofReal_comp.mul_const Complex.I)
  convert hcomb using 1
  have hz : (x : ℂ) + (y : ℂ) * Complex.I - w = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b]
  rw [hz]
  have hz_ne : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hb him
  apply inv_eq_of_mul_eq_one_right
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hdenC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
  calc ((a : ℂ) + (b : ℂ) * Complex.I) *
        (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I)
      = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2 * (Complex.I * Complex.I)) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
    _ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
        rw [hI2]; push_cast; ring
    _ = 1 := div_self hdenC

/-- Derivative of `vertPolePrim w x` equals `I * ((x + y * I) - w)⁻¹` whenever `x ≠ w.re`. -/
theorem hasDerivAt_vertPolePrim (w : ℂ) {x : ℝ} (hx : x ≠ w.re) (y : ℝ) :
    HasDerivAt (vertPolePrim w x) (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) y := by
  set a : ℝ := x - w.re
  set b : ℝ := y - w.im
  have ha : a ≠ 0 := sub_ne_zero.mpr hx
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hden_ne : a ^ 2 + b ^ 2 ≠ 0 := hden.ne'
  have hd_lin : HasDerivAt (fun t : ℝ => t - w.im) 1 y := (hasDerivAt_id y).sub_const w.im
  have hd_sq : HasDerivAt (fun t : ℝ => a ^ 2 + (t - w.im) ^ 2) (2 * b) y := by
    have h1 := (hd_lin.pow 2).const_add (a ^ 2)
    simpa [b] using h1
  have hd_log :
      HasDerivAt (fun t : ℝ => Real.log (a ^ 2 + (t - w.im) ^ 2) / 2)
        (b / (a ^ 2 + b ^ 2)) y := by
    have h1 := (hd_sq.log hden_ne).div_const 2
    convert h1 using 1
    field_simp [hden_ne]
    ring
  have hd_div : HasDerivAt (fun t : ℝ => (t - w.im) / a) (1 / a) y :=
    hd_lin.div_const a
  have hd_atan :
      HasDerivAt (fun t : ℝ => Real.arctan ((t - w.im) / a))
        (a / (a ^ 2 + b ^ 2)) y := by
    have h1 := (Real.hasDerivAt_arctan (b / a)).comp y hd_div
    have hval : 1 / (1 + (b / a) ^ 2) * (1 / a) = a / (a ^ 2 + b ^ 2) := by
      have hpos : 0 < 1 + (b / a) ^ 2 := by positivity
      field_simp [ha, hden_ne, hpos.ne']
    rw [hval] at h1
    exact h1
  have hcomb :
      HasDerivAt (vertPolePrim w x)
        (((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) y := by
    unfold vertPolePrim
    exact hd_log.ofReal_comp.add (hd_atan.ofReal_comp.mul_const Complex.I)
  convert hcomb using 1
  have hz : (x : ℂ) + (y : ℂ) * Complex.I - w = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b]
  rw [hz]
  have hz_ne : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    exact ha hre
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hdenC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
  rw [mul_inv_eq_iff_eq_mul₀ hz_ne]
  calc Complex.I
      = Complex.I * (((a ^ 2 + b ^ 2 : ℝ) : ℂ) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ)) := by
        rw [div_self hdenC, mul_one]
    _ = (((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) *
          ((a : ℂ) + (b : ℂ) * Complex.I) := by
        push_cast
        have : Complex.I * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) =
            ((b : ℂ) + (a : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) := by
          calc Complex.I * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)
              = (b : ℂ) * (a : ℂ) + (a : ℂ) ^ 2 * Complex.I + (b : ℂ) ^ 2 * Complex.I +
                  (a : ℂ) * (b : ℂ) * (Complex.I * Complex.I) := by rw [hI2]; ring
            _ = ((b : ℂ) + (a : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) := by ring
        calc Complex.I * (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2))
            = (Complex.I * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by ring
          _ = (((b : ℂ) + (a : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I)) /
                ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by rw [this]
          _ = ((b : ℂ) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) +
                (a : ℂ) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * Complex.I) *
                ((a : ℂ) + (b : ℂ) * Complex.I) := by ring

/-- **Exact Simple-Pole Winding Theorem on `GuinandWeilBox` (`∮ (s - w)⁻¹ ds = 2πi`):**
Proved unconditionally via explicit `log`/`arctan` primitives and `Real.arctan_inv_of_pos`. -/
theorem guinandWeilRectIntegral_inv_sub_eq_two_pi_I
    (box : GuinandWeilBox) {w : ℂ} (hw : box.memInterior w) :
    guinandWeilRectIntegral box (fun s => (s - w)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hy_bot : (-box.T) ≠ w.im := by linarith [hw.2.2.1]
  have hy_top : box.T ≠ w.im := by linarith [hw.2.2.2]
  have hx_left : box.leftRe ≠ w.re := by linarith [hw.1]
  have hx_right : box.rightRe ≠ w.re := by linarith [hw.2.1]
  have hcont_h : ∀ y : ℝ, y ≠ w.im →
      Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) := fun y hy =>
    Continuous.inv₀
      (((Complex.continuous_ofReal.add continuous_const).sub continuous_const))
      (fun x h0 => hy (by have := congrArg Complex.im h0; simp at this; linarith))
  have hcont_v : ∀ x : ℝ, x ≠ w.re →
      Continuous (fun y : ℝ => Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) := fun x hx =>
    continuous_const.mul <| Continuous.inv₀
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))
      (fun y h0 => hx (by have := congrArg Complex.re h0; simp at this; linarith))
  have hbot :
      (∫ x : ℝ in box.leftRe..box.rightRe, ((x : ℂ) + (-box.T : ℝ) * Complex.I - w)⁻¹) =
        horizPolePrim w (-box.T) box.rightRe - horizPolePrim w (-box.T) box.leftRe := by
    have heq : (fun x : ℝ => ((x : ℂ) + (-box.T : ℝ) * Complex.I - w)⁻¹) =
        fun x : ℝ => ((x : ℂ) + ((-box.T : ℝ) : ℂ) * Complex.I - w)⁻¹ := rfl
    rw [heq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_horizPolePrim w hy_bot x)
      ((hcont_h (-box.T) hy_bot).intervalIntegrable _ _)
  have htop :
      (∫ x : ℝ in box.leftRe..box.rightRe, ((x : ℂ) + (box.T : ℝ) * Complex.I - w)⁻¹) =
        horizPolePrim w box.T box.rightRe - horizPolePrim w box.T box.leftRe :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_horizPolePrim w hy_top x)
      ((hcont_h box.T hy_top).intervalIntegrable _ _)
  have hright :
      Complex.I * (∫ y : ℝ in (-box.T)..box.T, ((box.rightRe : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) =
        vertPolePrim w box.rightRe box.T - vertPolePrim w box.rightRe (-box.T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_vertPolePrim w hx_right y)
      ((hcont_v box.rightRe hx_right).intervalIntegrable _ _)
  have hleft :
      Complex.I * (∫ y : ℝ in (-box.T)..box.T, ((box.leftRe : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) =
        vertPolePrim w box.leftRe box.T - vertPolePrim w box.leftRe (-box.T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_vertPolePrim w hx_left y)
      ((hcont_v box.leftRe hx_left).intervalIntegrable _ _)
  unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
  rw [hbot, htop, hright, hleft]
  set u₁ : ℝ := w.re - box.leftRe
  set u₂ : ℝ := box.rightRe - w.re
  set v₁ : ℝ := w.im - (-box.T)
  set v₂ : ℝ := box.T - w.im
  have hu₁ : 0 < u₁ := by dsimp [u₁]; linarith [hw.1]
  have hu₂ : 0 < u₂ := by dsimp [u₂]; linarith [hw.2.1]
  have hv₁ : 0 < v₁ := by dsimp [v₁]; linarith [hw.2.2.1]
  have hv₂ : 0 < v₂ := by dsimp [v₂]; linarith [hw.2.2.2]
  have h_corner : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.arctan (a / b) + Real.arctan (b / a) = Real.pi / 2 := by
    intro a b ha hb
    have hinv : b / a = (a / b)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos ha hb)]
    ring
  have hc1 := h_corner u₂ v₁ hu₂ hv₁
  have hc2 := h_corner u₁ v₁ hu₁ hv₁
  have hc3 := h_corner u₂ v₂ hu₂ hv₂
  have hc4 := h_corner u₁ v₂ hu₁ hv₂
  have ha1 : (box.rightRe - w.re) / (-box.T - w.im) = -(u₂ / v₁) := by
    dsimp [u₂, v₁]; rw [← div_neg]; congr 1; ring
  have ha2 : (box.leftRe - w.re) / (-box.T - w.im) = u₁ / v₁ := by
    dsimp [u₁, v₁]; rw [show box.leftRe - w.re = -u₁ by dsimp [u₁]; ring,
      show -box.T - w.im = -v₁ by dsimp [v₁]; ring, neg_div_neg_eq]
  have ha3 : (box.rightRe - w.re) / (box.T - w.im) = u₂ / v₂ := rfl
  have ha4 : (box.leftRe - w.re) / (box.T - w.im) = -(u₁ / v₂) := by
    dsimp [u₁, v₂]; rw [← neg_div]; congr 1; ring
  have ha5 : (box.T - w.im) / (box.rightRe - w.re) = v₂ / u₂ := rfl
  have ha6 : (-box.T - w.im) / (box.rightRe - w.re) = -(v₁ / u₂) := by
    dsimp [v₁, u₂]; rw [← neg_div]; congr 1; ring
  have ha7 : (box.T - w.im) / (box.leftRe - w.re) = -(v₂ / u₁) := by
    dsimp [v₂, u₁]; rw [← div_neg]; congr 1; ring
  have ha8 : (-box.T - w.im) / (box.leftRe - w.re) = v₁ / u₁ := by
    dsimp [v₁, u₁]; rw [show -box.T - w.im = -v₁ by dsimp [v₁]; ring,
      show box.leftRe - w.re = -u₁ by dsimp [u₁]; ring, neg_div_neg_eq]
  unfold horizPolePrim vertPolePrim
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
      Real.arctan_neg, Real.arctan_neg, Real.arctan_neg, Real.arctan_neg]
  apply Complex.ext
  · simp; ring
  · simp
    linarith

/-- **Normalized Residue of `(s - w)⁻¹` Around an Interior Point Equals `1`:** -/
theorem normalized_guinandWeilRectIntegral_inv_sub
    (box : GuinandWeilBox) {w : ℂ} (hw : box.memInterior w) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        guinandWeilRectIntegral box (fun s => (s - w)⁻¹) = 1 := by
  rw [guinandWeilRectIntegral_inv_sub_eq_two_pi_I box hw]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  exact inv_mul_cancel₀ hne

/-- **Boundary Congruence for `guinandWeilRectIntegral`:** -/
theorem guinandWeilRectIntegral_congr_boundary
    (box : GuinandWeilBox) {g₁ g₂ : ℂ → ℂ}
    (hEq : ∀ s : ℂ, box.memBoundary s → g₁ s = g₂ s) :
    guinandWeilRectIntegral box g₁ = guinandWeilRectIntegral box g₂ := by
  have hle_x : box.leftRe ≤ box.rightRe := box.leftRe_le_rightRe
  have hle_y : -box.T ≤ box.T := by linarith [box.hT]
  unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
  have hbot :
      (∫ x : ℝ in box.leftRe..box.rightRe, g₁ ((x : ℂ) + (-box.T : ℝ) * Complex.I)) =
      ∫ x : ℝ in box.leftRe..box.rightRe, g₂ ((x : ℂ) + (-box.T : ℝ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun x hx => hEq _ (Or.inl ⟨?_, Or.inl (by simp)⟩)
    rw [Set.uIcc_of_le hle_x] at hx
    simpa using hx
  have htop :
      (∫ x : ℝ in box.leftRe..box.rightRe, g₁ ((x : ℂ) + (box.T : ℝ) * Complex.I)) =
      ∫ x : ℝ in box.leftRe..box.rightRe, g₂ ((x : ℂ) + (box.T : ℝ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun x hx => hEq _ (Or.inl ⟨?_, Or.inr (by simp)⟩)
    rw [Set.uIcc_of_le hle_x] at hx
    simpa using hx
  have hright :
      (∫ y : ℝ in (-box.T)..box.T, g₁ ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-box.T)..box.T, g₂ ((box.rightRe : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy => hEq _ (Or.inr ⟨Or.inr (by simp), ?_⟩)
    rw [Set.uIcc_of_le hle_y] at hy
    simpa using hy
  have hleft :
      (∫ y : ℝ in (-box.T)..box.T, g₁ ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-box.T)..box.T, g₂ ((box.leftRe : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy => hEq _ (Or.inr ⟨Or.inl (by simp), ?_⟩)
    rw [Set.uIcc_of_le hle_y] at hy
    simpa using hy
  rw [hbot, htop, hright, hleft]

/-- **Scalar Linearity of `guinandWeilRectIntegral`:** -/
theorem guinandWeilRectIntegral_const_mul
    (box : GuinandWeilBox) (c : ℂ) (g : ℂ → ℂ) :
    guinandWeilRectIntegral box (fun s => c * g s) =
      c * guinandWeilRectIntegral box g := by
  unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Continuous-on-Boundary Integrability Helper:** -/
theorem continuousOn_boundary_intervalIntegrable
    (box : GuinandWeilBox) {g : ℂ → ℂ}
    (hcont : ContinuousOn g {s : ℂ | box.memBoundary s}) :
    IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-box.T : ℝ) * Complex.I)) volume box.leftRe box.rightRe ∧
    IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (box.T : ℝ) * Complex.I)) volume box.leftRe box.rightRe ∧
    IntervalIntegrable (fun y : ℝ => g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) volume (-box.T) box.T ∧
    IntervalIntegrable (fun y : ℝ => g ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) volume (-box.T) box.T := by
  have hle_x : box.leftRe ≤ box.rightRe := box.leftRe_le_rightRe
  have hle_y : -box.T ≤ box.T := by linarith [box.hT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_x]
    exact hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_x]
    exact hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_y]
    exact hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_y]
    exact hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)

/-- **Additivity of `guinandWeilRectIntegral` for Boundary-Continuous Functions:** -/
theorem guinandWeilRectIntegral_add
    (box : GuinandWeilBox) {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ {s : ℂ | box.memBoundary s})
    (h₂ : ContinuousOn g₂ {s : ℂ | box.memBoundary s}) :
    guinandWeilRectIntegral box (fun s => g₁ s + g₂ s) =
      guinandWeilRectIntegral box g₁ + guinandWeilRectIntegral box g₂ := by
  obtain ⟨h1b, h1t, h1r, h1l⟩ := continuousOn_boundary_intervalIntegrable box h₁
  obtain ⟨h2b, h2t, h2r, h2l⟩ := continuousOn_boundary_intervalIntegrable box h₂
  unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
  rw [intervalIntegral.integral_add h1b h2b, intervalIntegral.integral_add h1t h2t,
      intervalIntegral.integral_add h1r h2r, intervalIntegral.integral_add h1l h2l]
  ring

private theorem continuousOn_finset_sum_complex
    {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hcont : ∀ i ∈ S, ContinuousOn (f i) t) :
    ContinuousOn (fun s => ∑ i ∈ S, f i s) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a S ha ih =>
    have hfun : (fun s => ∑ i ∈ insert a S, f i s) =
        fun s => f a s + ∑ i ∈ S, f i s := by
      ext s; exact Finset.sum_insert ha
    rw [hfun]
    exact (hcont a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hcont i (Finset.mem_insert_of_mem hi))

/-- **Finite-Sum Linearity of `guinandWeilRectIntegral`:** -/
theorem guinandWeilRectIntegral_finset_sum
    {ι : Type*} (box : GuinandWeilBox) (S : Finset ι) (f : ι → ℂ → ℂ)
    (hcont : ∀ i ∈ S, ContinuousOn (f i) {s : ℂ | box.memBoundary s}) :
    guinandWeilRectIntegral box (fun s => ∑ i ∈ S, f i s) =
      ∑ i ∈ S, guinandWeilRectIntegral box (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
    simp
  | @insert a S ha ih =>
    have hcont_a : ContinuousOn (f a) {s : ℂ | box.memBoundary s} :=
      hcont a (Finset.mem_insert_self a S)
    have hcont_S : ∀ i ∈ S, ContinuousOn (f i) {s : ℂ | box.memBoundary s} :=
      fun i hi => hcont i (Finset.mem_insert_of_mem hi)
    have hcont_sum : ContinuousOn (fun s => ∑ i ∈ S, f i s) {s : ℂ | box.memBoundary s} :=
      continuousOn_finset_sum_complex S hcont_S
    have hfun : (fun s => ∑ i ∈ insert a S, f i s) =
        fun s => f a s + ∑ i ∈ S, f i s := by
      ext s; exact Finset.sum_insert ha
    rw [hfun, guinandWeilRectIntegral_add box hcont_a hcont_sum, ih hcont_S, Finset.sum_insert ha]

/-- **Unconditional Meromorphic Rectangular Cauchy Residue Theorem on `GuinandWeilBox`:**
If `Z : Finset ℂ` consists of interior poles of `box`, `h` is complex-differentiable on
`box.closedRect`, and `g s = (∑ w ∈ Z, c w * (s - w)⁻¹) + h s` along the boundary of `box`,
then `(2πi)⁻¹ ∮_{∂box} g(s) ds = ∑ w ∈ Z, c w`. -/
theorem guinandWeilRectIntegral_meromorphic_simple_poles
    (box : GuinandWeilBox) (Z : Finset ℂ) (c : ℂ → ℂ) {g h : ℂ → ℂ}
    (hZ : ∀ w ∈ Z, box.memInterior w)
    (hh : DifferentiableOn ℂ h box.closedRect)
    (hdecomp : ∀ s : ℂ, box.memBoundary s → g s = (∑ w ∈ Z, c w * (s - w)⁻¹) + h s) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * guinandWeilRectIntegral box g =
      ∑ w ∈ Z, c w := by
  have hsub_boundary : {s : ℂ | box.memBoundary s} ⊆ box.closedRect := by
    intro s hs
    unfold GuinandWeilBox.closedRect
    rcases hs with ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩
    · refine ⟨hx, ?_⟩
      change s.im ∈ Icc (-box.T) box.T
      rw [hy]; exact ⟨le_rfl, by linarith [box.hT]⟩
    · refine ⟨hx, ?_⟩
      change s.im ∈ Icc (-box.T) box.T
      rw [hy]; exact ⟨by linarith [box.hT], le_rfl⟩
    · refine ⟨?_, hy⟩
      change s.re ∈ Icc box.leftRe box.rightRe
      rw [hx]; exact ⟨le_rfl, box.leftRe_le_rightRe⟩
    · refine ⟨?_, hy⟩
      change s.re ∈ Icc box.leftRe box.rightRe
      rw [hx]; exact ⟨box.leftRe_le_rightRe, le_rfl⟩
  have hcont_h : ContinuousOn h {s : ℂ | box.memBoundary s} :=
    hh.continuousOn.mono hsub_boundary
  have hcont_pole : ∀ w ∈ Z,
      ContinuousOn (fun s : ℂ => c w * (s - w)⁻¹) {s : ℂ | box.memBoundary s} := by
    intro w hw
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro s hs
    exact sub_ne_zero.mpr (box.ne_of_memInterior_memBoundary (hZ w hw) hs)
  have hcont_sum :
      ContinuousOn (fun s : ℂ => ∑ w ∈ Z, c w * (s - w)⁻¹) {s : ℂ | box.memBoundary s} :=
    continuousOn_finset_sum_complex Z hcont_pole
  rw [guinandWeilRectIntegral_congr_boundary box hdecomp,
      guinandWeilRectIntegral_add box hcont_sum hcont_h,
      guinandWeilRectIntegral_eq_zero_of_differentiableOn box hh,
      add_zero,
      guinandWeilRectIntegral_finset_sum box Z (fun w s => c w * (s - w)⁻¹) hcont_pole,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [guinandWeilRectIntegral_const_mul,
      show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (c w * guinandWeilRectIntegral box (fun s => (s - w)⁻¹)) =
        c w * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral box (fun s => (s - w)⁻¹)) by ring,
      normalized_guinandWeilRectIntegral_inv_sub box (hZ w hw), mul_one]

/-- **Discharging `h_cauchy_residue` for `weilZetaContourIntegrand` from Principal-Part Decomposition:**
Whenever `weilZetaContourIntegrand pw` admits a finite simple-pole principal-part expansion
over `zeroSet.zeros` (with residues `f̂(criticalStripToSpectral ρ)`) plus the pole/trace
principal part at `s = 1` (residue `-(explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)`)
and a holomorphic remainder on `box.closedRect`, the exact `h_cauchy_residue` identity in
`mkPaleyWienerContourSequenceFromTop` holds unconditionally. -/
theorem guinandWeilRectIntegral_weilZeta_of_principal_part
    (box : GuinandWeilBox) (zeroSet : BoxEnclosedZeroSet box)
    (pw : PaleyWienerTestFunction)
    (hZ_int : ∀ ρ ∈ zeroSet.zeros, box.memInterior ρ)
    (h1_not_mem : (1 : ℂ) ∉ zeroSet.zeros)
    (h_hol : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h box.closedRect ∧
      ∀ s : ℂ, box.memBoundary s →
        weilZetaContourIntegrand pw s =
          (∑ ρ ∈ zeroSet.zeros,
              loopMellinFourierTransform pw.f (criticalStripToSpectral ρ) * (s - ρ)⁻¹) +
            (-(explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)) * (s - 1)⁻¹ +
            h s) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
      finiteZeroSpectralSum pw.f zeroSet.zeros -
        (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f) := by
  classical
  obtain ⟨h, hh, hdecomp⟩ := h_hol
  have h1_int : box.memInterior (1 : ℂ) := by
    unfold GuinandWeilBox.memInterior GuinandWeilBox.leftRe GuinandWeilBox.rightRe
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [box.hσ₀, box.hT]
  let Z' : Finset ℂ := insert (1 : ℂ) zeroSet.zeros
  let c : ℂ → ℂ := fun w =>
    if w = 1 then -(explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)
    else loopMellinFourierTransform pw.f (criticalStripToSpectral w)
  have hZ' : ∀ w ∈ Z', box.memInterior w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · exact h1_int
    · exact hZ_int w hmem
  have hdecomp' : ∀ s : ℂ, box.memBoundary s →
      weilZetaContourIntegrand pw s = (∑ w ∈ Z', c w * (s - w)⁻¹) + h s := by
    intro s hs
    rw [hdecomp s hs, Finset.sum_insert h1_not_mem]
    have hsum_eq :
        ∑ w ∈ zeroSet.zeros, c w * (s - w)⁻¹ =
        ∑ ρ ∈ zeroSet.zeros,
          loopMellinFourierTransform pw.f (criticalStripToSpectral ρ) * (s - ρ)⁻¹ := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ 1 := fun h1 => h1_not_mem (h1 ▸ hρ)
      simp [c, hne1]
    rw [hsum_eq]
    simp only [c, ↓reduceIte]
    ring
  rw [guinandWeilRectIntegral_meromorphic_simple_poles box Z' c hZ' hh hdecomp',
      Finset.sum_insert h1_not_mem]
  have hsum_c :
      ∑ w ∈ zeroSet.zeros, c w = finiteZeroSpectralSum pw.f zeroSet.zeros := by
    unfold finiteZeroSpectralSum
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hne1 : ρ ≠ 1 := fun h1 => h1_not_mem (h1 ▸ hρ)
    simp [c, hne1]
  rw [hsum_c]
  simp only [c, ↓reduceIte]
  ring

end GeometricSingularityLoop
