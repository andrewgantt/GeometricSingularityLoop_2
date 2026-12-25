module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace GeometricSingularityLoop

private lemma riemannZeta_ne_zero_ge_one {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  rw [← DirichletCharacter.LFunction_modOne_eq]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs

private lemma riemannZeta_trivial_of_le_zero {s : ℂ} (h_le : s.re ≤ 0) (hs : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    simp [riemannZeta_zero] at hs
  have h1s_re : 1 ≤ (1 - s).re := by simp; linarith
  have h1s_ne : 1 - s ≠ 1 := fun h1 => hs0 (by linear_combination -h1)
  have h1s_ne_zero : 1 - s ≠ 0 := fun h0 => by rw [h0] at h1s_re; norm_num at h1s_re
  have h_nz : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_ge_one h1s_re h1s_ne
  rw [riemannZeta_def_of_ne_zero h1s_ne_zero] at h_nz
  have h_comp_1s : completedRiemannZeta (1 - s) ≠ 0 := fun hc0 => h_nz (by rw [hc0, zero_div])
  have h_comp_s : completedRiemannZeta s ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    exact h_comp_1s
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hs
  have h_gam0 : s.Gammaℝ = 0 := hs.resolve_left h_comp_s
  obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp h_gam0
  cases m with
  | zero =>
    simp at hm
    exact absurd hm hs0
  | succ n =>
    refine ⟨n, ?_⟩
    push_cast [Nat.cast_succ] at hm ⊢
    linear_combination hm

structure HilbertPolyaBridgeHypotheses where
  critical_strip_zero_on_line :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

theorem gsl_canonical_riemann_hypothesis
    (h : HilbertPolyaBridgeHypotheses) :
    _root_.RiemannHypothesis := by
  unfold _root_.RiemannHypothesis
  intro s hs htriv hs1
  have h_lt_one : s.re < 1 := by
    by_contra h_ge
    push Not at h_ge
    exact riemannZeta_ne_zero_ge_one h_ge hs1 hs
  have h_pos : 0 < s.re := by
    by_contra h_le
    push Not at h_le
    exact htriv (riemannZeta_trivial_of_le_zero h_le hs)
  exact h.critical_strip_zero_on_line s h_pos h_lt_one hs

end GeometricSingularityLoop

end
