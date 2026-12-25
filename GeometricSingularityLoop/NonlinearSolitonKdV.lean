module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.NonlinearSoliton

def sechSq (z : ℝ) : ℝ := 1 / ((Real.cosh z) ^ 2)
def kdvHamiltonianEnergy (κ : ℝ) : ℝ := -(32 / 5 : ℝ) * (κ ^ 5)

lemma sechSq_bounds (z : ℝ) : 0 < sechSq z ∧ sechSq z ≤ 1 := by
  unfold sechSq
  have h_id := Real.cosh_sq_sub_sinh_sq z
  have h_sinh := sq_nonneg (Real.sinh z)
  have h_ge : 1 ≤ (Real.cosh z) ^ 2 := by linarith
  have h_pos : 0 < (Real.cosh z) ^ 2 := by linarith
  exact ⟨one_div_pos.mpr h_pos, (div_le_one h_pos).mpr h_ge⟩

theorem mod46_kdv_binding_energy_negative (κ : ℝ) (hκ : 0 < κ) :
    kdvHamiltonianEnergy κ < 0 := by
  unfold kdvHamiltonianEnergy; have hκ5 : 0 < κ ^ 5 := pow_pos hκ 5; linarith

end GeometricSingularityLoop.NonlinearSoliton

end
