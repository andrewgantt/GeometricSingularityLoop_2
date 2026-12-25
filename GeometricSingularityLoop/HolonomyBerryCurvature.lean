module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.DifferentialGeometry

def closedLoopBerryPhase (gamma_0 delta_chi : ℝ) : ℝ := gamma_0 - delta_chi
def nineStageTotalPhase (φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ φ₇ φ₈ φ₉ : ℝ) : ℝ :=
  φ₁ + φ₂ + φ₃ + φ₄ + φ₅ + φ₆ + φ₇ + φ₈ + φ₉

theorem mod35_berry_holonomy_gauge_invariance (gamma_0 : ℝ) (n : ℤ) :
    Real.cos (closedLoopBerryPhase gamma_0 (2 * Real.pi * (n : ℝ))) = Real.cos gamma_0 := by
  unfold closedLoopBerryPhase
  have h : gamma_0 - 2 * Real.pi * (n : ℝ) = gamma_0 + (-n : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

theorem mod35_palindromic_loop_phase_cancellation (φ₁ φ₂ φ₃ φ₄ φ₅ : ℝ) :
    nineStageTotalPhase φ₁ φ₂ φ₃ φ₄ φ₅ (-φ₄) (-φ₃) (-φ₂) (-φ₁) = φ₅ := by
  unfold nineStageTotalPhase; ring

theorem mod35_chern_quantization_wilson_loop (C : ℤ) :
    Real.cos (2 * Real.pi * (C : ℝ)) = 1 := by
  have h : 2 * Real.pi * (C : ℝ) = 0 + (C : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_zero]

end GeometricSingularityLoop.DifferentialGeometry

end
