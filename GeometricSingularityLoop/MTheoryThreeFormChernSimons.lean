module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.MTheoryThreeForm

noncomputable section

def chernSimonsDensity (c g : ℝ) : ℝ :=
  (1 / 6) * c * g ^ 2

def parityInvert3Form (c : ℝ) : ℝ := -c

def parityInvert4Form (g : ℝ) : ℝ := -g

def V_flux_D11 (V11 Lam11 : ℝ) : ℝ :=
  V11 * (2 * Lam11 - 1) ^ 2

def shiftedFluxNumber (k : ℤ) (p1 : ℝ) : ℝ :=
  (k : ℝ) + (1 / 4) * p1

theorem chernSimons_parity_odd (c g : ℝ) :
    chernSimonsDensity (parityInvert3Form c) (parityInvert4Form g) =
      -chernSimonsDensity c g := by
  unfold chernSimonsDensity parityInvert3Form parityInvert4Form
  ring

theorem kinetic4Form_parity_even (g : ℝ) :
    (1 / 2 : ℝ) * (parityInvert4Form g) ^ 2 = (1 / 2 : ℝ) * g ^ 2 := by
  unfold parityInvert4Form
  ring

theorem V_flux_D11_swap_invariant (V11 Lam11 : ℝ) :
    V_flux_D11 V11 (1 - Lam11) = V_flux_D11 V11 Lam11 := by
  unfold V_flux_D11
  ring

theorem V_flux_D11_nonneg {V11 Lam11 : ℝ} (hV : 0 < V11) :
    0 ≤ V_flux_D11 V11 Lam11 := by
  unfold V_flux_D11
  exact mul_nonneg (le_of_lt hV) (sq_nonneg _)

theorem V_flux_D11_eq_zero_iff {V11 Lam11 : ℝ} (hV : 0 < V11) :
    V_flux_D11 V11 Lam11 = 0 ↔ Lam11 = 1 / 2 := by
  unfold V_flux_D11
  constructor
  · intro h
    have hsq : (2 * Lam11 - 1) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hV)
    have hlin : 2 * Lam11 - 1 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [h]
    ring

theorem shiftedFlux_unit_step (k : ℤ) (p1 : ℝ) :
    shiftedFluxNumber (k + 1) p1 - shiftedFluxNumber k p1 = 1 := by
  unfold shiftedFluxNumber
  push_cast
  ring

end
end GeometricSingularityLoop.MTheoryThreeForm

end
