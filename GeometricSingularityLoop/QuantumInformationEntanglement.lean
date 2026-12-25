module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.QuantumInformation

def twoLevelPurity (p : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2
def linearEntanglementEntropy (p : ℝ) : ℝ := 1 - twoLevelPurity p

theorem mod40_purity_bounds (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) ≤ twoLevelPurity p ∧ twoLevelPurity p ≤ 1 := by
  unfold twoLevelPurity; constructor
  · have : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg (2 * p - 1); linarith
  · have : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1); linarith

theorem mod40_bipartition_entropy_symmetry (p : ℝ) :
    linearEntanglementEntropy (1 - p) = linearEntanglementEntropy p := by
  unfold linearEntanglementEntropy twoLevelPurity; ring

end GeometricSingularityLoop.QuantumInformation

end
