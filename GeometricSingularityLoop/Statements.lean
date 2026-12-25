module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import GeometricSingularityLoop.DirichletSingularityLoopGRH

@[expose] public section

namespace GeometricSingularityLoop.Statements

open Complex DirichletCharacter

abbrev GlobalGTOMSpectralBridge : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    TwistedHilbertPolyaBridgeHypotheses N χ

theorem riemannHypothesis
    (hBridge : GlobalGTOMSpectralBridge) :
    _root_.RiemannHypothesis :=
  gsl_canonical_riemann_hypothesis_of_twisted (hBridge 1 1)

theorem riemannZeta_eq_zero_re
    (hBridge : GlobalGTOMSpectralBridge)
    (s : ℂ) (hs : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hs1 : s ≠ 1) :
    s.re = 1 / 2 :=
  gsl_riemannZeta_eq_zero_re_of_twisted (hBridge 1 1) s hs htriv hs1

theorem LFunction_ne_zero_of_half_lt_re
    (hBridge : GlobalGTOMSpectralBridge)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 / 2 < s.re) (h1 : χ = 1 → s ≠ 1) :
    χ.LFunction s ≠ 0 :=
  gsl_LFunction_ne_zero_of_half_lt_re hBridge χ hs h1

theorem LFunction_eq_zero_re
    (hBridge : GlobalGTOMSpectralBridge)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1 / 2 :=
  gsl_LFunction_eq_zero_re hBridge χ h0 h1 hz

theorem LFunction_eq_zero_re_of_isPrimitive
    (hBridge : GlobalGTOMSpectralBridge)
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1 / 2 :=
  gsl_LFunction_eq_zero_re_of_isPrimitive hBridge hprim h0 h1 hz

end GeometricSingularityLoop.Statements

end
