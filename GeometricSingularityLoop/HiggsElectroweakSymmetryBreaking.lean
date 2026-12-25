module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.ElectroweakHiggs
def higgsPotential (μ_sq lam φ : ℝ) : ℝ := μ_sq * (φ ^ 2) + lam * (φ ^ 4)
def higgsVEV (μ_sq lam : ℝ) : ℝ := Real.sqrt (-μ_sq / lam)
def higgsBosonMassSq (μ_sq lam : ℝ) : ℝ := 2 * lam * (higgsVEV μ_sq lam) ^ 2
def wBosonMass (g v : ℝ) : ℝ := (1 / 2 : ℝ) * g * v
def zBosonMass (g g_prime v : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sqrt (g ^ 2 + g_prime ^ 2) * v
def weinbergCosTheta (g g_prime : ℝ) : ℝ := g / Real.sqrt (g ^ 2 + g_prime ^ 2)
theorem mod52_verify_higgs_electroweak_breaking
    (μ_sq lam φ g g_prime : ℝ)
    (hμ : μ_sq < 0) (hlam : 0 < lam) (hg : 0 < g) (hgp : 0 < g_prime) :
    let v := higgsVEV μ_sq lam
    (-(μ_sq ^ 2) / (4 * lam) ≤ higgsPotential μ_sq lam φ) ∧
    (0 < v) ∧
    (0 < higgsBosonMassSq μ_sq lam) ∧
    (wBosonMass g v = zBosonMass g g_prime v * weinbergCosTheta g g_prime) ∧
    (0 < wBosonMass g v ∧ wBosonMass g v < zBosonMass g g_prime v) := by
  intro v
  dsimp only [v]
  unfold higgsPotential higgsVEV higgsBosonMassSq wBosonMass zBosonMass weinbergCosTheta at *
  have h_ratio : 0 < -μ_sq / lam := div_pos (by linarith) hlam
  have hv_pos : 0 < Real.sqrt (-μ_sq / lam) := Real.sqrt_pos.mpr h_ratio
  have hv_sq : (Real.sqrt (-μ_sq / lam)) ^ 2 = -μ_sq / lam := Real.sq_sqrt (le_of_lt h_ratio)
  have h_sum : 0 < g ^ 2 + g_prime ^ 2 := by
    have := sq_pos_of_ne_zero (ne_of_gt hg)
    have := sq_pos_of_ne_zero (ne_of_gt hgp)
    linarith
  have hsqrt : 0 < Real.sqrt (g ^ 2 + g_prime ^ 2) := Real.sqrt_pos.mpr h_sum
  refine ⟨?_, hv_pos, ?_, ?_, ?_⟩
  · have h_diff : μ_sq * φ ^ 2 + lam * φ ^ 4 - -(μ_sq ^ 2) / (4 * lam) =
        lam * (φ ^ 2 + μ_sq / (2 * lam)) ^ 2 := by field_simp [ne_of_gt hlam]; ring
    have := mul_nonneg (le_of_lt hlam) (sq_nonneg (φ ^ 2 + μ_sq / (2 * lam)))
    linarith
  · have h_pos_prod : 0 < 2 * lam * (Real.sqrt (-μ_sq / lam)) ^ 2 :=
      mul_pos (mul_pos (by norm_num) hlam) (sq_pos_of_ne_zero (ne_of_gt hv_pos))
    exact h_pos_prod
  · field_simp [ne_of_gt hsqrt]
  · constructor
    · positivity
    · have hgp2 : 0 < g_prime ^ 2 := sq_pos_of_ne_zero (ne_of_gt hgp)
      have : g < Real.sqrt (g ^ 2 + g_prime ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
      nlinarith
end GeometricSingularityLoop.ElectroweakHiggs

end
