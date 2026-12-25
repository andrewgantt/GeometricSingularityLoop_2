import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
noncomputable section
namespace GeometricSingularityLoop.ConformalFieldTheory
def minimalModelCentralCharge (m : ℕ) : ℝ := 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))
def cardyEntropy (c Δ : ℝ) : ℝ := 2 * Real.pi * Real.sqrt ((c * Δ) / 6)
theorem mod56_minimal_model_unitarity_bounds (m : ℕ) (hm : 3 ≤ m) :
    (1 / 2 : ℝ) ≤ minimalModelCentralCharge m ∧ minimalModelCentralCharge m < 1 := by
  unfold minimalModelCentralCharge
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have h_prod : (12 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
  have h_le : 6 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by have := div_pos (by norm_num : (0 : ℝ) < 6) (by linarith); linarith⟩
theorem mod56_cardy_entropy_positive (c Δ : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) :
    0 < cardyEntropy c Δ := by
  unfold cardyEntropy
  exact mul_pos (by linarith [Real.pi_pos]) (Real.sqrt_pos.mpr (div_pos (mul_pos hc hΔ) (by norm_num)))
end GeometricSingularityLoop.ConformalFieldTheory
