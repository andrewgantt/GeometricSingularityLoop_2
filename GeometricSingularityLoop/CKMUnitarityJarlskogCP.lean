module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.CKMFlavorCP
def ckmFirstRowNormSq (θ₁₂ θ₁₃ : ℝ) : ℝ :=
  (Real.cos θ₁₂ * Real.cos θ₁₃) ^ 2 +
  (Real.sin θ₁₂ * Real.cos θ₁₃) ^ 2 +
  (Real.sin θ₁₃) ^ 2
def jarlskogInvariant (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : ℝ :=
  Real.cos θ₁₂ * (Real.cos θ₁₃) ^ 2 * Real.cos θ₂₃ *
  Real.sin θ₁₂ * Real.sin θ₁₃ * Real.sin θ₂₃ * Real.sin δ
theorem mod53_ckm_first_row_unitarity (θ₁₂ θ₁₃ : ℝ) :
    ckmFirstRowNormSq θ₁₂ θ₁₃ = 1 := by
  unfold ckmFirstRowNormSq
  have h : (Real.cos θ₁₂ * Real.cos θ₁₃) ^ 2 + (Real.sin θ₁₂ * Real.cos θ₁₃) ^ 2 =
      ((Real.cos θ₁₂) ^ 2 + (Real.sin θ₁₂) ^ 2) * (Real.cos θ₁₃) ^ 2 := by ring
  rw [h, Real.cos_sq_add_sin_sq, one_mul, Real.cos_sq_add_sin_sq]
theorem mod53_jarlskog_cp_conserving_limits (θ₁₂ θ₁₃ θ₂₃ : ℝ) :
    jarlskogInvariant θ₁₂ θ₁₃ θ₂₃ 0 = 0 ∧
    jarlskogInvariant θ₁₂ θ₁₃ θ₂₃ Real.pi = 0 := by
  unfold jarlskogInvariant
  exact ⟨by rw [Real.sin_zero]; ring, by rw [Real.sin_pi]; ring⟩
end GeometricSingularityLoop.CKMFlavorCP

end
