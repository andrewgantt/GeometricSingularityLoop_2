module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


namespace GeometricSingularityLoop.QuantumBellNonlocality

noncomputable section

def classicalCHSHBound : ℝ := 2

def tsirelsonCHSHBound : ℝ := 2 * Real.sqrt 2

theorem tsirelson_violates_classical_chsh :
    classicalCHSHBound < tsirelsonCHSHBound := by
  unfold classicalCHSHBound tsirelsonCHSHBound
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem tsirelson_sq_eq_eight :
    tsirelsonCHSHBound ^ 2 = 8 := by
  unfold tsirelsonCHSHBound
  calc
    (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
    _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
    _ = 8 := by norm_num

end
end GeometricSingularityLoop.QuantumBellNonlocality

end
