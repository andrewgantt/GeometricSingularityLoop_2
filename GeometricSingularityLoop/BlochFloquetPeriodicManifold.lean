module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def blochDispersion (E0 t a k : ℝ) : ℝ := E0 - 2 * t * Real.cos (k * a)
theorem mod29_bloch_reciprocal_periodicity (E0 t a k : ℝ) (h_a : a ≠ 0) :
    blochDispersion E0 t a (k + (2 * Real.pi / a)) = blochDispersion E0 t a k := by
  unfold blochDispersion
  have h_arg : (k + 2 * Real.pi / a) * a = k * a + 2 * Real.pi := by field_simp [h_a]
  rw [h_arg, Real.cos_add_two_pi]
end GeometricSingularityLoop.MaterialsPhysics

end
