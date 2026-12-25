import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace GeometricSingularityLoop.NoetherSymmetry

def noetherAngularMomentum (m x y vx vy : ℝ) : ℝ := m * (x * vy - y * vx)
def covariantPhaseRate (dphi_dt q A0 : ℝ) : ℝ := dphi_dt + q * A0

theorem mod37_noether_charge_conserved (m R ω θ : ℝ) :
    noetherAngularMomentum m (R * Real.cos θ) (R * Real.sin θ)
      (-R * ω * Real.sin θ) (R * ω * Real.cos θ) = m * R ^ 2 * ω := by
  unfold noetherAngularMomentum
  have h : m * ((R * Real.cos θ) * (R * ω * Real.cos θ) - (R * Real.sin θ) * (-R * ω * Real.sin θ)) =
      m * R ^ 2 * ω * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
  rw [h, Real.cos_sq_add_sin_sq]; ring

theorem mod37_local_u1_covariant_invariance (dphi_dt dchi_dt q A0 : ℝ) (h_q : q ≠ 0) :
    covariantPhaseRate (dphi_dt + dchi_dt) q (A0 - dchi_dt / q) = covariantPhaseRate dphi_dt q A0 := by
  unfold covariantPhaseRate; field_simp [h_q]; ring

end GeometricSingularityLoop.NoetherSymmetry
