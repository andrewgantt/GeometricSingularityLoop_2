module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.NavierStokesFluid

def viscousEnergyRate (ν Ω : ℝ) : ℝ := -2 * ν * Ω
def kelvinCirculationRate (ν flux : ℝ) : ℝ := -ν * flux

theorem mod47_viscous_energy_dissipation (ν Ω : ℝ) (hν : 0 < ν) (hΩ : 0 < Ω) :
    viscousEnergyRate ν Ω < 0 := by
  unfold viscousEnergyRate; nlinarith

theorem mod47_kelvin_circulation_inviscid_invariant (flux : ℝ) :
    kelvinCirculationRate 0 flux = 0 := by
  unfold kelvinCirculationRate; ring

end GeometricSingularityLoop.NavierStokesFluid

end
