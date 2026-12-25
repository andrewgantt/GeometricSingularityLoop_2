module

public import Mathlib.Analysis.Complex.Basic
public import GeometricSingularityLoop.LiPositivityCriterion

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Cayley Numerator-Denominator Identity (`1 - 1 / ρ = (ρ - 1) / ρ`):** -/
theorem liCayleyCoordinate_eq_div {ρ : ℂ} (hρ : ρ ≠ 0) :
    liCayleyCoordinate ρ = (ρ - 1) / ρ := by
  unfold liCayleyCoordinate
  field_simp [hρ]

/-- **Norm-Squared Difference Identity (`‖ρ - 1‖^2 - ‖ρ‖^2 = 1 - 2 * ρ.re`):**
Establishes the exact geometric link between the disk condition `|1 - 1/ρ| ≤ 1`
and the half-plane condition `Re(ρ) ≥ 1/2`. -/
theorem normSq_sub_one_sub_normSq (ρ : ℂ) :
    Complex.normSq (ρ - 1) - Complex.normSq ρ = 1 - 2 * ρ.re := by
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
  ring

/-- **Converse Geometric Half-Plane Bound (`‖ρ - 1‖ ≤ ‖ρ‖ ↔ 1/2 ≤ ρ.re`):** -/
theorem norm_sub_one_le_norm_iff_half_le_re (ρ : ℂ) :
    ‖ρ - 1‖ ≤ ‖ρ‖ ↔ 1 / 2 ≤ ρ.re := by
  have hsq : ‖ρ - 1‖ ≤ ‖ρ‖ ↔ Complex.normSq (ρ - 1) ≤ Complex.normSq ρ := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg (ρ - 1)) (norm_nonneg ρ)).symm
  rw [hsq]
  have hid := normSq_sub_one_sub_normSq ρ
  constructor <;> intro h <;> linarith

end GeometricSingularityLoop
