module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.QuantumOscillator

def qhoEnergyLevel (hbar ω : ℝ) (n : ℕ) : ℝ := hbar * ω * ((n : ℝ) + (1 / 2 : ℝ))
def bosonicLadderCommutatorEigenvalue (n : ℕ) : ℤ := ((n : ℤ) + 1) - (n : ℤ)

theorem mod49_zero_point_energy_positive (hbar ω : ℝ) (hh : 0 < hbar) (hω : 0 < ω) :
    0 < qhoEnergyLevel hbar ω 0 := by
  unfold qhoEnergyLevel; simp only [Nat.cast_zero, zero_add]
  exact mul_pos (mul_pos hh hω) (by norm_num)

theorem mod49_canonical_ladder_commutator (n : ℕ) :
    bosonicLadderCommutatorEigenvalue n = 1 := by
  unfold bosonicLadderCommutatorEigenvalue; ring

end GeometricSingularityLoop.QuantumOscillator

end
