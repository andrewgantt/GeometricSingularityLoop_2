module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.GaugeAnomaly
def Y_QL : ℝ := 1 / 3
def Y_uRc : ℝ := -4 / 3
def Y_dRc : ℝ := 2 / 3
def Y_LL : ℝ := -1
def Y_eRc : ℝ := 2
def mixedGravitationalU1Trace : ℝ := 6 * Y_QL + 3 * Y_uRc + 3 * Y_dRc + 2 * Y_LL + 1 * Y_eRc
def cubicU1TriangleTrace : ℝ := 6 * (Y_QL ^ 3) + 3 * (Y_uRc ^ 3) + 3 * (Y_dRc ^ 3) + 2 * (Y_LL ^ 3) + 1 * (Y_eRc ^ 3)
def mixedSU3U1Trace : ℝ := 2 * Y_QL + Y_uRc + Y_dRc
def mixedSU2U1Trace : ℝ := 3 * Y_QL + Y_LL
def gellMannNishijimaCharge (I3 Y : ℝ) : ℝ := I3 + Y / 2
theorem mod51_verify_gauge_anomaly_cancellation :
    (mixedGravitationalU1Trace = 0) ∧
    (cubicU1TriangleTrace = 0) ∧
    (mixedSU3U1Trace = 0 ∧ mixedSU2U1Trace = 0) ∧
    (gellMannNishijimaCharge (1 / 2) Y_QL = 2 / 3 ∧
     gellMannNishijimaCharge (-1 / 2) Y_QL = -1 / 3 ∧
     gellMannNishijimaCharge (1 / 2) Y_LL = 0 ∧
     gellMannNishijimaCharge (-1 / 2) Y_LL = -1) := by
  unfold mixedGravitationalU1Trace cubicU1TriangleTrace mixedSU3U1Trace mixedSU2U1Trace
    gellMannNishijimaCharge Y_QL Y_uRc Y_dRc Y_LL Y_eRc
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
end GeometricSingularityLoop.GaugeAnomaly

end
