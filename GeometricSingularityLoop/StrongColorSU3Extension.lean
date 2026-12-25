module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def su3QuadraticCasimir (g_strong : ℝ) : ℝ := (4 / 3 : ℝ) * (g_strong ^ 2)
theorem mod27_su3_casimir_strict_pos (g_strong : ℝ) (h_g : g_strong ≠ 0) :
    0 < su3QuadraticCasimir g_strong := by
  unfold su3QuadraticCasimir
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero h_g)
end GeometricSingularityLoop.MaterialsPhysics

end
