module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def skinModeAmplitude (beta_abs psi0_abs : ℝ) (n : ℕ) : ℝ := (beta_abs ^ n) * psi0_abs
theorem mod31_skin_edge_localization
    (beta_abs psi0_abs : ℝ) (n : ℕ)
    (h_beta_pos : 0 < beta_abs) (h_beta_lt : beta_abs < 1)
    (h_psi0 : 0 < psi0_abs) (h_n : 0 < n) :
    skinModeAmplitude beta_abs psi0_abs n < psi0_abs := by
  unfold skinModeAmplitude
  have h_pow : beta_abs ^ n < 1 := pow_lt_one₀ (le_of_lt h_beta_pos) h_beta_lt (Nat.ne_of_gt h_n)
  calc beta_abs ^ n * psi0_abs < 1 * psi0_abs := mul_lt_mul_of_pos_right h_pow h_psi0
    _ = psi0_abs := one_mul psi0_abs
end GeometricSingularityLoop.MaterialsPhysics

end
