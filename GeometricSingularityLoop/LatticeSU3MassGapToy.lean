module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
structure LatticeGaugeConfig where
  beta : ℝ
  plaquette_coupling : ℝ
  h_beta : 0 < beta
  h_coupling : 0 < plaquette_coupling
def latticeMassGap (cfg : LatticeGaugeConfig) : ℝ := cfg.beta * cfg.plaquette_coupling
theorem mod24_lattice_mass_gap_positive (cfg : LatticeGaugeConfig) :
    0 < latticeMassGap cfg := mul_pos cfg.h_beta cfg.h_coupling
end GeometricSingularityLoop.MaterialsPhysics

end
