module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.QuantumErrorCorrection
def maxCorrectableErrors (d : ℕ) : ℕ := (d - 1) / 2
def satisfiesQuantumSingleton (n k d : ℕ) : Prop := 1 ≤ d ∧ k + 2 * (d - 1) ≤ n
theorem mod58_code_distance_and_singleton (d t : ℕ) (hd : 2 * t + 1 ≤ d) :
    t ≤ maxCorrectableErrors d ∧ satisfiesQuantumSingleton 5 1 3 := by
  unfold maxCorrectableErrors satisfiesQuantumSingleton
  exact ⟨by omega, ⟨by norm_num, by norm_num⟩⟩
end GeometricSingularityLoop.QuantumErrorCorrection

end
