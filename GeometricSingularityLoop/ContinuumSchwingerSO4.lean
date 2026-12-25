module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def euclideanNormSq4D (x0 x1 x2 x3 : ℝ) : ℝ := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
def schwingerTwoPoint (m r_sq : ℝ) : ℝ := 1 / (r_sq + m ^ 2)
theorem mod28_schwinger_so4_positivity (m x0 x1 x2 x3 : ℝ) (h_m : m ≠ 0) :
    0 < schwingerTwoPoint m (euclideanNormSq4D x0 x1 x2 x3) := by
  unfold schwingerTwoPoint euclideanNormSq4D
  apply one_div_pos.mpr
  have hm : 0 < m ^ 2 := sq_pos_of_ne_zero h_m
  have hx : 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by positivity
  linarith
end GeometricSingularityLoop.MaterialsPhysics

end
