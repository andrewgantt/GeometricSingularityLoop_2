module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.SpinStatistics

def diracEnergySq (p m c_light : ℝ) : ℝ := (p ^ 2) * (c_light ^ 2) + (m ^ 2) * (c_light ^ 4)
def spinExchangeParity (two_s : ℕ) : ℤ := (-1 : ℤ) ^ two_s

theorem mod44_dirac_massive_energy_positive (p m c_light : ℝ) (hm : m ≠ 0) (hc : c_light ≠ 0) :
    0 < diracEnergySq p m c_light := by
  unfold diracEnergySq
  have hp : 0 ≤ (p ^ 2) * (c_light ^ 2) := by positivity
  have hm_pos : 0 < (m ^ 2) * (c_light ^ 4) := by positivity
  linarith

theorem mod44_spin_statistics_parity (n : ℕ) :
    spinExchangeParity (2 * n) = 1 ∧ spinExchangeParity (2 * n + 1) = -1 := by
  unfold spinExchangeParity; constructor
  · rw [pow_mul]; norm_num
  · rw [pow_add, pow_mul]; norm_num

end GeometricSingularityLoop.SpinStatistics

end
