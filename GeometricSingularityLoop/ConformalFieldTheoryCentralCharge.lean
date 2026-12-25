module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.ConformalFieldTheory
def minimalModelCentralCharge (m : ℕ) : ℝ := 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))
def cardyEntropy (c Δ : ℝ) : ℝ := 2 * Real.pi * Real.sqrt ((c * Δ) / 6)
theorem mod56_minimal_model_unitarity_bounds (m : ℕ) (hm : 3 ≤ m) :
    (1 / 2 : ℝ) ≤ minimalModelCentralCharge m ∧ minimalModelCentralCharge m < 1 := by
  unfold minimalModelCentralCharge
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_prod : (12 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
  have h_le : 6 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_den : 0 < (m : ℝ) * ((m : ℝ) + 1) := by linarith
  have h_pos : 0 < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := div_pos (by norm_num) h_den
  exact ⟨by linarith, by linarith⟩
theorem mod56_cardy_entropy_positive (c Δ : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) :
    0 < cardyEntropy c Δ := by
  unfold cardyEntropy
  exact mul_pos (by linarith [Real.pi_pos]) (Real.sqrt_pos.mpr (div_pos (mul_pos hc hΔ) (by norm_num)))
end GeometricSingularityLoop.ConformalFieldTheory

end
