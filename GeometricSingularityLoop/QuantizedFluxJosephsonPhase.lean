module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.JosephsonSuperconductivity

def fluxQuantum (h_planck e_charge : ℝ) : ℝ := h_planck / (2 * e_charge)
def dcJosephsonCurrent (I_c dphi : ℝ) : ℝ := I_c * Real.sin dphi

theorem mod45_flux_quantum_positive (h_planck e_charge : ℝ) (hh : 0 < h_planck) (he : 0 < e_charge) :
    0 < fluxQuantum h_planck e_charge := by
  unfold fluxQuantum; exact div_pos hh (by linarith)

theorem mod45_dc_josephson_current_bounds (I_c dphi : ℝ) (hIc : 0 ≤ I_c) :
    -I_c ≤ dcJosephsonCurrent I_c dphi ∧ dcJosephsonCurrent I_c dphi ≤ I_c := by
  unfold dcJosephsonCurrent
  have h1 := Real.neg_one_le_sin dphi; have h2 := Real.sin_le_one dphi
  constructor <;> nlinarith

end GeometricSingularityLoop.JosephsonSuperconductivity

end
