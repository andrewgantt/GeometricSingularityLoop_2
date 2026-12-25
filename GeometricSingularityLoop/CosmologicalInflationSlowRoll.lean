module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.CosmologicalInflation

noncomputable section

def slowRollEpsilon (M_P V V_prime : ℝ) : ℝ :=
  (M_P ^ 2 / 2) * (V_prime / V) ^ 2

def scalarSpectralTilt (eps eta : ℝ) : ℝ :=
  1 - 6 * eps + 2 * eta

def tensorToScalarRatio (eps : ℝ) : ℝ :=
  16 * eps

theorem slowRollEpsilon_nonneg (M_P V V_prime : ℝ) :
    0 ≤ slowRollEpsilon M_P V V_prime := by
  unfold slowRollEpsilon
  have h1 : 0 ≤ M_P ^ 2 / 2 := by positivity
  have h2 : 0 ≤ (V_prime / V) ^ 2 := sq_nonneg _
  exact mul_nonneg h1 h2

theorem inflation_red_tilt_regime {eps eta : ℝ}
    (_heps : 0 < eps) (heta : eta < 3 * eps) :
    scalarSpectralTilt eps eta < 1 := by
  unfold scalarSpectralTilt
  linarith

theorem tensorToScalar_consistency {eps : ℝ} (_heps : 0 ≤ eps) :
    0 ≤ tensorToScalarRatio eps := by
  unfold tensorToScalarRatio
  linarith

end
end GeometricSingularityLoop.CosmologicalInflation

end
