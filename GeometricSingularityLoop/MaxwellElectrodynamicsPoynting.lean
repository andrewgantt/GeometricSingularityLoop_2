module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.MaxwellElectrodynamics

def emEnergyDensity (ε₀ μ₀ Ex Ey Ez Bx By Bz : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ε₀ * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) + (Bx ^ 2 + By ^ 2 + Bz ^ 2) / μ₀)

theorem mod48_em_energy_density_strict_pos_E
    (ε₀ μ₀ Ex Ey Ez Bx By Bz : ℝ) (hε : 0 < ε₀) (hμ : 0 < μ₀) (hEx : Ex ≠ 0) :
    0 < emEnergyDensity ε₀ μ₀ Ex Ey Ez Bx By Bz := by
  unfold emEnergyDensity
  have hE : 0 < ε₀ * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) := by positivity
  have hB : 0 ≤ (Bx ^ 2 + By ^ 2 + Bz ^ 2) / μ₀ := by positivity
  linarith

end GeometricSingularityLoop.MaxwellElectrodynamics

end
