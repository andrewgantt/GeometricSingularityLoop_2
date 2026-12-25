module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.WilsonianRG
def wilsonBetaFunction (eps b g : ℝ) : ℝ := -eps * g + b * (g ^ 2)
def correlationExponentNu (y_t : ℝ) : ℝ := 1 / y_t
def susceptibilityExponentGamma (ν η : ℝ) : ℝ := ν * (2 - η)
theorem mod59_wilson_fisher_and_exponents
    (eps b y_t η : ℝ) (hb : 0 < b) (hyt : 0 < y_t) (hη : η < 2) :
    wilsonBetaFunction eps b (eps / b) = 0 ∧
    0 < susceptibilityExponentGamma (correlationExponentNu y_t) η := by
  unfold wilsonBetaFunction correlationExponentNu susceptibilityExponentGamma
  constructor
  · field_simp [ne_of_gt hb]; ring
  · exact mul_pos (one_div_pos.mpr hyt) (by linarith)
end GeometricSingularityLoop.WilsonianRG

end
