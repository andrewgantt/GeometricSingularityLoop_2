module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.BlackHoleHawkingPage

noncomputable section

def bekensteinHawkingEntropy (A l_P : ℝ) : ℝ :=
  A / (4 * l_P ^ 2)

def hawkingTemperature (hbar c G M : ℝ) : ℝ :=
  hbar * c ^ 3 / (8 * Real.pi * G * M)

def pageCurveEntropy (S_rad S_bh : ℝ) : ℝ :=
  min S_rad S_bh

theorem bekensteinHawkingEntropy_pos {A l_P : ℝ}
    (hA : 0 < A) (hlP : 0 < l_P) :
    0 < bekensteinHawkingEntropy A l_P := by
  unfold bekensteinHawkingEntropy
  positivity

theorem hawkingTemperature_pos {hbar c G M : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hG : 0 < G) (hM : 0 < M) :
    0 < hawkingTemperature hbar c G M := by
  unfold hawkingTemperature
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem pageCurve_unitary_bound {S_rad S_bh : ℝ}
    (h1 : 0 ≤ S_rad) (h2 : 0 ≤ S_bh) :
    0 ≤ pageCurveEntropy S_rad S_bh ∧
    pageCurveEntropy S_rad S_bh ≤ S_bh := by
  unfold pageCurveEntropy
  exact ⟨le_min h1 h2, min_le_right S_rad S_bh⟩

end
end GeometricSingularityLoop.BlackHoleHawkingPage

end
