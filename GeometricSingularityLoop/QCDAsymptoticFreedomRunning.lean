module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.QCDAsymptoticFreedom
def qcdBeta0 (N_f : ℕ) : ℝ := 11 - (2 / 3 : ℝ) * (N_f : ℝ)
def runningAlphaS (N_f : ℕ) (Q Λ_QCD : ℝ) : ℝ :=
  (2 * Real.pi) / ((qcdBeta0 N_f) * Real.log (Q / Λ_QCD))
theorem mod55_qcd_beta0_positive (N_f : ℕ) (hNf : N_f ≤ 16) :
    0 < qcdBeta0 N_f ∧ qcdBeta0 6 = 7 := by
  unfold qcdBeta0
  exact ⟨by have : (N_f : ℝ) ≤ 16 := Nat.cast_le.mpr hNf; linarith, by norm_num⟩
theorem mod55_running_alpha_s_positive
    (N_f : ℕ) (Q Λ_QCD : ℝ) (hNf : N_f ≤ 16) (hΛ : 0 < Λ_QCD) (hQ : Λ_QCD < Q) :
    0 < runningAlphaS N_f Q Λ_QCD := by
  unfold runningAlphaS
  have hβ0 := (mod55_qcd_beta0_positive N_f hNf).1
  have hlog := Real.log_pos ((one_lt_div hΛ).mpr hQ)
  exact div_pos (by linarith [Real.pi_pos]) (mul_pos hβ0 hlog)
end GeometricSingularityLoop.QCDAsymptoticFreedom

end
