module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.HolographicAdSCFT
def ryuTakayanagiEntropy (area_gamma G_N : ℝ) : ℝ := area_gamma / (4 * G_N)
def brownHenneauxCentralCharge (L_ads G_N : ℝ) : ℝ := (3 * L_ads) / (2 * G_N)
theorem mod57_ryu_takayanagi_and_central_charge_pos
    (area_gamma L_ads G_N : ℝ) (hA : 0 < area_gamma) (hL : 0 < L_ads) (hG : 0 < G_N) :
    0 < ryuTakayanagiEntropy area_gamma G_N ∧ 0 < brownHenneauxCentralCharge L_ads G_N := by
  unfold ryuTakayanagiEntropy brownHenneauxCentralCharge
  exact ⟨div_pos hA (by linarith), div_pos (by linarith) (by linarith)⟩
end GeometricSingularityLoop.HolographicAdSCFT

end
