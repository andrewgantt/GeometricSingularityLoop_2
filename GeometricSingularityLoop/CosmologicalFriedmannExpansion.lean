module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.CosmologicalExpansion

def friedmannAccelerationFactor (G_const ρ w : ℝ) : ℝ :=
  -((4 * Real.pi * G_const * ρ) / 3) * (1 + 3 * w)

theorem mod43_dark_energy_cosmic_acceleration
    (G_const ρ w : ℝ) (hG : 0 < G_const) (hρ : 0 < ρ) (hw : w < -(1 / 3 : ℝ)) :
    0 < friedmannAccelerationFactor G_const ρ w := by
  unfold friedmannAccelerationFactor
  have h_pref : 0 < (4 * Real.pi * G_const * ρ) / 3 := by
    have h1 : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
    have h2 : 0 < 4 * Real.pi * G_const * ρ := mul_pos (mul_pos h1 hG) hρ
    linarith
  have h_eos : 1 + 3 * w < 0 := by linarith
  nlinarith

end GeometricSingularityLoop.CosmologicalExpansion

end
