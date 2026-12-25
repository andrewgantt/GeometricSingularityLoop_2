module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.PMNSNeutrino
def pmnsTransitionProb (θ dm_sq L E : ℝ) : ℝ :=
  (Real.sin (2 * θ)) ^ 2 * (Real.sin (dm_sq * L / (4 * E))) ^ 2
def pmnsSurvivalProb (θ dm_sq L E : ℝ) : ℝ :=
  1 - pmnsTransitionProb θ dm_sq L E
def oscillationWavelength (dm_sq E : ℝ) : ℝ :=
  (4 * Real.pi * E) / dm_sq
theorem mod54_pmns_probability_unitarity (θ dm_sq L E : ℝ) :
    pmnsSurvivalProb θ dm_sq L E + pmnsTransitionProb θ dm_sq L E = 1 := by
  unfold pmnsSurvivalProb; ring
theorem mod54_oscillation_wavelength_positive (dm_sq E : ℝ) (hdm : 0 < dm_sq) (hE : 0 < E) :
    0 < oscillationWavelength dm_sq E := by
  unfold oscillationWavelength
  exact div_pos (mul_pos (by linarith [Real.pi_pos]) hE) hdm
end GeometricSingularityLoop.PMNSNeutrino

end
