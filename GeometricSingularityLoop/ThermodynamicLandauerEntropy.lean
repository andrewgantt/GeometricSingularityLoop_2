module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.ThermodynamicEntropy

def bekensteinHawkingEntropy (k_B l_P A : ℝ) : ℝ := (k_B * A) / (4 * l_P ^ 2)
def landauerMinWork (k_B T : ℝ) : ℝ := k_B * T * Real.log 2

theorem mod42_bekenstein_hawking_positive (k_B l_P A : ℝ) (hk : 0 < k_B) (hl : l_P ≠ 0) (hA : 0 < A) :
    0 < bekensteinHawkingEntropy k_B l_P A := by
  unfold bekensteinHawkingEntropy
  have hden : 0 < 4 * l_P ^ 2 := by have := sq_pos_of_ne_zero hl; linarith
  exact div_pos (mul_pos hk hA) hden

theorem mod42_landauer_erasure_positive (k_B T : ℝ) (hk : 0 < k_B) (hT : 0 < T) :
    0 < landauerMinWork k_B T :=
  mul_pos (mul_pos hk hT) (Real.log_pos (by norm_num))

end GeometricSingularityLoop.ThermodynamicEntropy

end
