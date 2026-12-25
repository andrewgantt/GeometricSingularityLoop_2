module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.SymplecticGeometry

def poissonBracket2D (df_dq df_dp dg_dq dg_dp : ℝ) : ℝ := df_dq * dg_dp - df_dp * dg_dq
def phaseSpaceJacobianDet (a b c d : ℝ) : ℝ := a * d - b * c
def loopHarmonicHamiltonian (ω q p : ℝ) : ℝ := (1 / 2 : ℝ) * ω * (q ^ 2 + p ^ 2)

theorem mod36_liouville_volume_preservation (θ : ℝ) :
    phaseSpaceJacobianDet (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) = 1 := by
  unfold phaseSpaceJacobianDet
  have h : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by ring
  rw [h, Real.cos_sq_add_sin_sq]

theorem mod36_euler_loop_energy_conservation (ω R θ : ℝ) :
    loopHarmonicHamiltonian ω (R * Real.cos θ) (R * Real.sin θ) = (1 / 2 : ℝ) * ω * R ^ 2 := by
  unfold loopHarmonicHamiltonian
  have h : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
  rw [h, Real.cos_sq_add_sin_sq]; ring

end GeometricSingularityLoop.SymplecticGeometry

end
