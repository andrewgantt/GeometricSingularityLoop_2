module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.MTheoryDualities

noncomputable section

def mTheoryCircleRadius (g_s l_s : ℝ) : ℝ :=
  g_s * l_s

def tDualRadius (alpha_prime R : ℝ) : ℝ :=
  alpha_prime / R

def sDualCoupling (g_s : ℝ) : ℝ :=
  1 / g_s

def gtomParityDual (Lam11 : ℝ) : ℝ :=
  1 - Lam11

theorem tDual_involution {alpha_prime R : ℝ}
    (ha : alpha_prime ≠ 0) (hR : R ≠ 0) :
    tDualRadius alpha_prime (tDualRadius alpha_prime R) = R := by
  unfold tDualRadius
  field_simp [ha, hR]

theorem sDual_involution {g_s : ℝ} (hg : g_s ≠ 0) :
    sDualCoupling (sDualCoupling g_s) = g_s := by
  unfold sDualCoupling
  field_simp [hg]

theorem gtomParityDual_involution (Lam11 : ℝ) :
    gtomParityDual (gtomParityDual Lam11) = Lam11 := by
  unfold gtomParityDual
  ring

theorem self_dual_fixed_points {alpha_prime R : ℝ}
    (hR : R ≠ 0) (hfix : R ^ 2 = alpha_prime) :
    tDualRadius alpha_prime R = R ∧
    sDualCoupling 1 = 1 ∧
    gtomParityDual (1 / 2) = 1 / 2 := by
  unfold tDualRadius sDualCoupling gtomParityDual
  refine ⟨?_, ?_, ?_⟩
  · rw [← hfix]
    field_simp [hR]
  · norm_num
  · norm_num

theorem mTheoryCircleRadius_pos {g_s l_s : ℝ}
    (hg : 0 < g_s) (hl : 0 < l_s) :
    0 < mTheoryCircleRadius g_s l_s := by
  unfold mTheoryCircleRadius
  positivity

end
end GeometricSingularityLoop.MTheoryDualities

end
