module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.RelativisticCurvature

def schwarzschildLapse (r_s r : ℝ) : ℝ := 1 - r_s / r
def kretschmannScalar (r_s r : ℝ) : ℝ := (12 * r_s ^ 2) / (r ^ 6)

theorem mod41_schwarzschild_exterior_bounds (r_s r : ℝ) (hrs : 0 < r_s) (hr : r_s < r) :
    0 < schwarzschildLapse r_s r ∧ schwarzschildLapse r_s r < 1 := by
  unfold schwarzschildLapse; have hr_pos : 0 < r := lt_trans hrs hr
  exact ⟨by have := (div_lt_one hr_pos).mpr hr; linarith, by have := div_pos hrs hr_pos; linarith⟩

theorem mod41_kretschmann_curvature_positive (r_s r : ℝ) (hrs : r_s ≠ 0) (hr : 0 < r) :
    0 < kretschmannScalar r_s r := by
  unfold kretschmannScalar
  have h1 : 0 < 12 * r_s ^ 2 := by have := sq_pos_of_ne_zero hrs; linarith
  exact div_pos h1 (pow_pos hr 6)

end GeometricSingularityLoop.RelativisticCurvature

end
