module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
structure RGStep where
  remainder_norm : ℝ
  gamma : ℝ
  h_rem_nonneg : 0 ≤ remainder_norm
  h_gamma_pos : 0 < gamma
  h_gamma_lt_one : gamma < 1
def nextRGRemainder (step : RGStep) : ℝ := step.gamma * step.remainder_norm
theorem mod26_rg_contraction_bound (step : RGStep) (h_strict : 0 < step.remainder_norm) :
    nextRGRemainder step < step.remainder_norm := by
  unfold nextRGRemainder
  calc step.gamma * step.remainder_norm < 1 * step.remainder_norm :=
        mul_lt_mul_of_pos_right step.h_gamma_lt_one h_strict
    _ = step.remainder_norm := one_mul step.remainder_norm
end GeometricSingularityLoop.MaterialsPhysics

end
