module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.SpectralZeta

def zetaRegDet (zeta_prime_zero : ℝ) : ℝ := Real.exp (-zeta_prime_zero)
def casimirVacuumEnergy1D (hbar_c L : ℝ) : ℝ := -(Real.pi * hbar_c) / (24 * L)

theorem mod39_zeta_det_strict_pos (zp : ℝ) : 0 < zetaRegDet zp := Real.exp_pos (-zp)

theorem mod39_casimir_energy_negative (hbar_c L : ℝ) (h_hc : 0 < hbar_c) (h_L : 0 < L) :
    casimirVacuumEnergy1D hbar_c L < 0 := by
  unfold casimirVacuumEnergy1D; rw [neg_div]
  have h_div : 0 < (Real.pi * hbar_c) / (24 * L) := div_pos (mul_pos Real.pi_pos h_hc) (by linarith)
  linarith

end GeometricSingularityLoop.SpectralZeta

end
