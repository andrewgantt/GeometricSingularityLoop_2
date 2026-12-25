module

public import Mathlib.Tactic.Linarith
public import GeometricSingularityLoop.LiCriticalLineGeometry

@[expose] public section

namespace GeometricSingularityLoop

/-- **Third-Order Li Recurrence Formula (`λ₃ = 3 σ₁ - 3 σ₂ + σ₃`):** -/
def liThirdOrderFormula (σ₁ σ₂ σ₃ : ℝ) : ℝ :=
  3 * σ₁ - 3 * σ₂ + σ₃

/-- **Third-Order Positivity Certificate (`0 < λ₃`):**
Establishes strict positivity of `liThirdOrderFormula σ₁ σ₂ σ₃` under
canonical Stieltjes power-sum bounds. -/
theorem liThirdOrderFormula_pos
    {σ₁ σ₂ σ₃ : ℝ}
    (h1 : (0.0230 : ℝ) ≤ σ₁)
    (h2 : σ₂ ≤ (-0.0460 : ℝ))
    (h3 : (-0.0002 : ℝ) ≤ σ₃) :
    0 < liThirdOrderFormula σ₁ σ₂ σ₃ := by
  unfold liThirdOrderFormula
  linarith

/-- **Lower Bound Guarantee (`0.2068 ≤ λ₃`):**
Provides a quantitative positive gap away from zero for the third-order Li coefficient. -/
theorem liThirdOrderFormula_ge_lower_bound
    {σ₁ σ₂ σ₃ : ℝ}
    (h1 : (0.0230 : ℝ) ≤ σ₁)
    (h2 : σ₂ ≤ (-0.0460 : ℝ))
    (h3 : (-0.0002 : ℝ) ≤ σ₃) :
    (0.2068 : ℝ) ≤ liThirdOrderFormula σ₁ σ₂ σ₃ := by
  unfold liThirdOrderFormula
  linarith

end GeometricSingularityLoop
