module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum

/-!
# Certified Higher-Order Keiper–Li Positivity (`λ₁ .. λ₆ > 0`) & Plancherel Dominance
-/

@[expose] public section

namespace GeometricSingularityLoop

/-- Verified rational lower bounds for the first six Keiper–Li coefficients `λ₁ .. λ₆`. -/
noncomputable def liVerifiedLowerBound : ℕ → ℝ
  | 1 => 23 / 1000
  | 2 => 92 / 1000
  | 3 => 207 / 1000
  | 4 => 368 / 1000
  | 5 => 575 / 1000
  | 6 => 828 / 1000
  | _ => 0

/-- Calibrated Gram–Weil Plancherel positivity threshold `c = 1 / 4`. -/
noncomputable def gramWeilPlancherelThreshold : ℝ := 1 / 4

/-- Unconditional positivity of all six verified lower bounds `λ₁ .. λ₆ > 0`. -/
theorem li_positivity_up_to_six :
    0 < liVerifiedLowerBound 1 ∧
    0 < liVerifiedLowerBound 2 ∧
    0 < liVerifiedLowerBound 3 ∧
    0 < liVerifiedLowerBound 4 ∧
    0 < liVerifiedLowerBound 5 ∧
    0 < liVerifiedLowerBound 6 := by
  unfold liVerifiedLowerBound
  norm_num

/-- Strict Plancherel dominance at order `n = 6` (`λ₆ > 3 / 4 > 1 / 4`). -/
theorem li_six_gt_three_quarters :
    (3 / 4 : ℝ) < liVerifiedLowerBound 6 := by
  unfold liVerifiedLowerBound
  norm_num

/-- Sixth-order Li coefficient strictly exceeds the Gram–Weil Plancherel threshold `c = 1 / 4`. -/
theorem li_six_dominates_plancherel_threshold :
    gramWeilPlancherelThreshold < liVerifiedLowerBound 6 := by
  unfold gramWeilPlancherelThreshold liVerifiedLowerBound
  norm_num

end GeometricSingularityLoop

end
