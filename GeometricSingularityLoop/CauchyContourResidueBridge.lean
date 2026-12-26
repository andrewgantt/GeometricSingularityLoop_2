module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import GeometricSingularityLoop.ContourWeilExplicitFormula

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set

/-- **Bottom-Left Corner of `GuinandWeilBox` (`(1/2 - σ₀) - I * T`):** -/
noncomputable def GuinandWeilBox.bottomLeft (box : GuinandWeilBox) : ℂ :=
  (box.leftRe : ℂ) + (-box.T : ℝ) * Complex.I

/-- **Top-Right Corner of `GuinandWeilBox` (`(1/2 + σ₀) + I * T`):** -/
noncomputable def GuinandWeilBox.topRight (box : GuinandWeilBox) : ℂ :=
  (box.rightRe : ℂ) + (box.T : ℂ) * Complex.I

@[simp] theorem GuinandWeilBox.bottomLeft_re (box : GuinandWeilBox) :
    box.bottomLeft.re = box.leftRe := by
  simp [GuinandWeilBox.bottomLeft]

@[simp] theorem GuinandWeilBox.bottomLeft_im (box : GuinandWeilBox) :
    box.bottomLeft.im = -box.T := by
  simp [GuinandWeilBox.bottomLeft]

@[simp] theorem GuinandWeilBox.topRight_re (box : GuinandWeilBox) :
    box.topRight.re = box.rightRe := by
  simp [GuinandWeilBox.topRight]

@[simp] theorem GuinandWeilBox.topRight_im (box : GuinandWeilBox) :
    box.topRight.im = box.T := by
  simp [GuinandWeilBox.topRight]

/-- **Horizontal Width of `GuinandWeilBox` (`rightRe - leftRe = 2 * σ₀`):** -/
theorem GuinandWeilBox.rightRe_sub_leftRe (box : GuinandWeilBox) :
    box.rightRe - box.leftRe = 2 * box.σ₀ := by
  unfold GuinandWeilBox.rightRe GuinandWeilBox.leftRe
  ring

theorem GuinandWeilBox.leftRe_le_rightRe (box : GuinandWeilBox) :
    box.leftRe ≤ box.rightRe := by
  have h := box.rightRe_sub_leftRe
  have hσ := box.hσ₀
  linarith

/-- **Closed Rectangular Domain `[1/2 - σ₀, 1/2 + σ₀] ×ℂ [-T, T]`:** -/
noncomputable def GuinandWeilBox.closedRect (box : GuinandWeilBox) : Set ℂ :=
  Icc box.leftRe box.rightRe ×ℂ Icc (-box.T) box.T

/-- **Horizontal Top-and-Bottom Contour Contribution (`bottom - top`):** -/
noncomputable def guinandWeilHorizontalIntegral (box : GuinandWeilBox) (g : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (-box.T : ℝ) * Complex.I)) -
    (∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (box.T : ℝ) * Complex.I))

/-- **Vertical Right-and-Left Contour Contribution (`I * (right - left)`):** -/
noncomputable def guinandWeilVerticalIntegral (box : GuinandWeilBox) (g : ℂ → ℂ) : ℂ :=
  Complex.I * (∫ y : ℝ in (-box.T)..box.T, g ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in (-box.T)..box.T, g ((box.leftRe : ℂ) + (y : ℂ) * Complex.I))

/-- **Full Counterclockwise Rectangular Boundary Integral on `GuinandWeilBox`:** -/
noncomputable def guinandWeilRectIntegral (box : GuinandWeilBox) (g : ℂ → ℂ) : ℂ :=
  guinandWeilHorizontalIntegral box g + guinandWeilVerticalIntegral box g

/-- **Cauchy–Goursat Rectangular Vanishing on `GuinandWeilBox`:**
Whenever `g` is complex-differentiable on the closed box `[1/2 - σ₀, 1/2 + σ₀] × [-T, T]`,
`guinandWeilRectIntegral box g = 0`. -/
theorem guinandWeilRectIntegral_eq_zero_of_differentiableOn
    (box : GuinandWeilBox) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g box.closedRect) :
    guinandWeilRectIntegral box g = 0 := by
  have hrect :
      Set.uIcc box.bottomLeft.re box.topRight.re ×ℂ Set.uIcc box.bottomLeft.im box.topRight.im =
        box.closedRect := by
    rw [box.bottomLeft_re, box.topRight_re, box.bottomLeft_im, box.topRight_im,
        Set.uIcc_of_le box.leftRe_le_rightRe, Set.uIcc_of_le (by linarith [box.hT])]
    rfl
  rw [← hrect] at hg
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    g box.bottomLeft box.topRight hg
  simp only [box.bottomLeft_re, box.topRight_re, box.bottomLeft_im, box.topRight_im,
    Complex.ofReal_neg, smul_eq_mul] at hcauchy
  unfold guinandWeilRectIntegral guinandWeilHorizontalIntegral guinandWeilVerticalIntegral
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hcauchy

/-- **Horizontal Edge Coordinate Strip Membership (`|((x : ℂ) ± I * T).re - 1/2| ≤ σ₀`):** -/
theorem horiz_point_re_sub_half_abs_le
    (box : GuinandWeilBox) {x : ℝ} (hx : x ∈ Icc box.leftRe box.rightRe) (ε : ℝ) :
    |((x : ℂ) + (ε : ℂ) * Complex.I).re - 1 / 2| ≤ box.σ₀ := by
  have hre : ((x : ℂ) + (ε : ℂ) * Complex.I).re = x := by simp
  rw [hre, abs_le]
  have h1 : box.leftRe ≤ x := hx.1
  have h2 : x ≤ box.rightRe := hx.2
  unfold GuinandWeilBox.leftRe at h1
  unfold GuinandWeilBox.rightRe at h2
  constructor <;> linarith

/-- **Horizontal Segment Integral Norm Bound (`‖guinandWeilHorizontalIntegral box g‖ ≤ 4 * σ₀ * M`):**
Whenever `‖g s‖ ≤ M` along both horizontal edges `Im(s) = ±box.T` for `Re(s) ∈ [leftRe, rightRe]`,
the total horizontal contour integral is bounded by `4 * box.σ₀ * M`. -/
theorem norm_guinandWeilHorizontalIntegral_le
    (box : GuinandWeilBox) (g : ℂ → ℂ) {M : ℝ}
    (hbound_bot : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖g ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ ≤ M)
    (hbound_top : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖g ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ M) :
    ‖guinandWeilHorizontalIntegral box g‖ ≤ 4 * box.σ₀ * M := by
  have hle : box.leftRe ≤ box.rightRe := box.leftRe_le_rightRe
  have hlen : |box.rightRe - box.leftRe| = 2 * box.σ₀ := by
    rw [box.rightRe_sub_leftRe, abs_of_pos (by linarith [box.hσ₀])]
  have hbot :
      ‖∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ ≤
        M * |box.rightRe - box.leftRe| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    exact hbound_bot x ⟨hx.1.le, hx.2⟩
  have htop :
      ‖∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤
        M * |box.rightRe - box.leftRe| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    exact hbound_top x ⟨hx.1.le, hx.2⟩
  unfold guinandWeilHorizontalIntegral
  calc ‖(∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (-box.T : ℝ) * Complex.I)) -
          (∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (box.T : ℝ) * Complex.I))‖
      ≤ ‖∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ +
          ‖∫ x : ℝ in box.leftRe..box.rightRe, g ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ :=
        norm_sub_le _ _
    _ ≤ M * |box.rightRe - box.leftRe| + M * |box.rightRe - box.leftRe| :=
        add_le_add hbot htop
    _ = 4 * box.σ₀ * M := by
        rw [hlen]
        ring

end GeometricSingularityLoop
