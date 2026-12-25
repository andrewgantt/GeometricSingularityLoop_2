module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section


namespace GeometricSingularityLoop.DirichletGRHBridge

noncomputable section

def GeneralizedRiemannHypothesisFor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ (s : ℂ), DirichletCharacter.LFunction χ s = 0 →
    0 < s.re → s.re < 1 → s.re = 1 / 2

theorem grh_critical_strip_from_spectral_axis
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (h_spec : ∀ (s : ℂ), DirichletCharacter.LFunction χ s = 0 →
      0 < s.re → s.re < 1 →
      ∃ (γ : ℝ), s = (1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :
    GeneralizedRiemannHypothesisFor χ := by
  intro s hs h0 h1
  obtain ⟨γ, rfl⟩ := h_spec s hs h0 h1
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

theorem grh_primitive_character_from_spectral_axis
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (_hprim : DirichletCharacter.IsPrimitive χ)
    (h_spec : ∀ (s : ℂ), DirichletCharacter.LFunction χ s = 0 →
      0 < s.re → s.re < 1 →
      ∃ (γ : ℝ), s = (1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :
    GeneralizedRiemannHypothesisFor χ :=
  grh_critical_strip_from_spectral_axis χ h_spec

end
end GeometricSingularityLoop.DirichletGRHBridge

end
