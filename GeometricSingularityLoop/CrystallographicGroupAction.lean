module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def crystalPotential2D (lam x y : ℝ) : ℝ := lam * (x ^ 4 + y ^ 4)
theorem mod30_c4_point_group_invariance (lam x y : ℝ) :
    crystalPotential2D lam (-y) x = crystalPotential2D lam x y := by
  unfold crystalPotential2D; ring
end GeometricSingularityLoop.MaterialsPhysics

end
