module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.M2M5Projection

noncomputable section

def dntQuantizationProduct (n kappa11 : ℝ) : ℝ :=
  2 * Real.pi * n / kappa11 ^ 2

def wrappedLoopTension (T_M2 R_c : ℝ) : ℝ :=
  2 * Real.pi * R_c * T_M2

def dualM5Tension (T_M2 kappa11 : ℝ) : ℝ :=
  2 * Real.pi / (kappa11 ^ 2 * T_M2)

def bpsExcessEnergySq (M Z : ℝ) : ℝ :=
  M ^ 2 - Z ^ 2

theorem dnt_fundamental_identity {T_M2 kappa11 : ℝ}
    (hT : T_M2 ≠ 0) (hk : kappa11 ≠ 0) :
    T_M2 * dualM5Tension T_M2 kappa11 = dntQuantizationProduct 1 kappa11 := by
  unfold dualM5Tension dntQuantizationProduct
  field_simp [hT, hk]

theorem wrappedLoopTension_pos {T_M2 R_c : ℝ}
    (hT : 0 < T_M2) (hR : 0 < R_c) :
    0 < wrappedLoopTension T_M2 R_c := by
  unfold wrappedLoopTension
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem wrappedLoopTension_linear_scaling (T_M2 R_c : ℝ) :
    wrappedLoopTension T_M2 (2 * R_c) = 2 * wrappedLoopTension T_M2 R_c := by
  unfold wrappedLoopTension
  ring

theorem bps_saturation_iff {M Z : ℝ} :
    bpsExcessEnergySq M Z = 0 ↔ M ^ 2 = Z ^ 2 := by
  unfold bpsExcessEnergySq
  exact sub_eq_zero

theorem bps_nonneg_of_abs_le {M Z : ℝ} (h : |Z| ≤ M) :
    0 ≤ bpsExcessEnergySq M Z := by
  unfold bpsExcessEnergySq
  have hM : 0 ≤ M := le_trans (abs_nonneg Z) h
  nlinarith [sq_abs Z, abs_nonneg Z]

end
end GeometricSingularityLoop.M2M5Projection

end
