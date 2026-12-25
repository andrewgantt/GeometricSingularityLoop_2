module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.MTheoryBridge

noncomputable section

def G55 (c_phi beta gamma lam5 : ℝ) : ℝ :=
  c_phi / (beta ^ 2 * gamma ^ 2 * lam5 ^ 2 * (1 - lam5) ^ 2)

def G11_11 (c_theta Lam11 : ℝ) : ℝ :=
  c_theta / (Lam11 * (1 - Lam11))

def Gamma5_55 (lam5 : ℝ) : ℝ :=
  (2 * lam5 - 1) / (lam5 * (1 - lam5))

def Gamma11_11_11 (Lam11 : ℝ) : ℝ :=
  (2 * Lam11 - 1) / (2 * Lam11 * (1 - Lam11))

def lam5_star (nu p q : ℝ) : ℝ :=
  (nu * q) ^ (1 / (p + q)) / (p ^ (1 / (p + q)) + (nu * q) ^ (1 / (p + q)))

def m5_sq (V5 beta gamma c_phi nu p q : ℝ) : ℝ :=
  (V5 * beta ^ 2 * gamma ^ 2 / c_phi) * (p + q) *
    (p ^ (q / (p + q))) * ((nu * q) ^ (p / (p + q)))

def m11_sq (V11 c_theta : ℝ) : ℝ :=
  2 * V11 / c_theta

theorem G55_pos {c_phi beta gamma lam5 : ℝ}
    (hc : 0 < c_phi) (hb : beta ≠ 0) (hg : gamma ≠ 0)
    (hl0 : 0 < lam5) (hl1 : lam5 < 1) :
    0 < G55 c_phi beta gamma lam5 := by
  unfold G55
  apply div_pos hc
  have h1 : 0 < beta ^ 2 := sq_pos_of_ne_zero hb
  have h2 : 0 < gamma ^ 2 := sq_pos_of_ne_zero hg
  have h3 : 0 < lam5 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hl0)
  have h4 : 0 < (1 - lam5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hl1))
  positivity

theorem G11_11_pos {c_theta Lam11 : ℝ}
    (hc : 0 < c_theta) (hL0 : 0 < Lam11) (hL1 : Lam11 < 1) :
    0 < G11_11 c_theta Lam11 := by
  unfold G11_11
  apply div_pos hc
  exact mul_pos hL0 (sub_pos.mpr hL1)

theorem G11_11_at_half (c_theta : ℝ) :
    G11_11 c_theta (1 / 2) = 4 * c_theta := by
  unfold G11_11
  ring

theorem connection_equilibrium_at_half :
    Gamma5_55 (1 / 2) = 0 ∧ Gamma11_11_11 (1 / 2) = 0 := by
  unfold Gamma5_55 Gamma11_11_11
  constructor <;> norm_num

theorem lam5_star_in_unit_interval {nu p q : ℝ}
    (hnu : 0 < nu) (hp : 0 < p) (hq : 0 < q) :
    0 < lam5_star nu p q ∧ lam5_star nu p q < 1 := by
  unfold lam5_star
  have hnuq : 0 < nu * q := mul_pos hnu hq
  have ha : 0 < (nu * q) ^ (1 / (p + q)) := Real.rpow_pos_of_pos hnuq _
  have hb : 0 < p ^ (1 / (p + q)) := Real.rpow_pos_of_pos hp _
  constructor
  · exact div_pos ha (add_pos hb ha)
  · rw [div_lt_one (add_pos hb ha)]
    linarith

theorem m5_sq_pos {V5 beta gamma c_phi nu p q : ℝ}
    (hV : 0 < V5) (hb : beta ≠ 0) (hg : gamma ≠ 0) (hc : 0 < c_phi)
    (hnu : 0 < nu) (hp : 0 < p) (hq : 0 < q) :
    0 < m5_sq V5 beta gamma c_phi nu p q := by
  unfold m5_sq
  have hb2 : 0 < beta ^ 2 := sq_pos_of_ne_zero hb
  have hg2 : 0 < gamma ^ 2 := sq_pos_of_ne_zero hg
  have hpq : 0 < p + q := add_pos hp hq
  have hnuq : 0 < nu * q := mul_pos hnu hq
  have hp_pow : 0 < p ^ (q / (p + q)) := Real.rpow_pos_of_pos hp _
  have hnuq_pow : 0 < (nu * q) ^ (p / (p + q)) := Real.rpow_pos_of_pos hnuq _
  positivity

theorem m11_sq_pos {V11 c_theta : ℝ} (hV : 0 < V11) (hc : 0 < c_theta) :
    0 < m11_sq V11 c_theta := by
  unfold m11_sq
  positivity

end
end GeometricSingularityLoop.MTheoryBridge

end
