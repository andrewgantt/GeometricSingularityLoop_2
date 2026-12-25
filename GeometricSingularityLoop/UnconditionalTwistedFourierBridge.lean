module

public import GeometricSingularityLoop.ExplicitWeilMaster
public import GeometricSingularityLoop.DirichletSingularityLoopGRH
public import GeometricSingularityLoop.TwistedOperatorSplit
public import GeometricSingularityLoop.UnconditionalFourierTailBridge

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

structure UnconditionalTwistedFourierCert (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) where
  spectrum : ℕ → ℝ
  spectrum_ne_zero : ∀ n : ℕ, spectrum n ≠ 0
  spectrum_sq_summable : Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)
  twisted_spectral_isolation :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)

theorem UnconditionalTwistedFourierCert.toTwistedBridgeHypotheses
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (cert : UnconditionalTwistedFourierCert N χ) :
    TwistedHilbertPolyaBridgeHypotheses N χ where
  critical_strip_zero_on_line s hs0 hs1 hz := by
    obtain ⟨n, hn⟩ := cert.twisted_spectral_isolation s hs0 hs1 hz
    have h_im := congrArg Complex.im hn
    simp only [criticalStripToSpectral, Complex.div_im, Complex.sub_im, Complex.sub_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.normSq_I] at h_im
    linarith

theorem globalGTOMSpectralBridge_of_unconditional_twisted_fourier
    (cert : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      UnconditionalTwistedFourierCert N χ) :
    Statements.GlobalGTOMSpectralBridge :=
  fun N _ χ => (cert N χ).toTwistedBridgeHypotheses

theorem all_five_alpoge_endpoints_of_unconditional_twisted_fourier
    (cert : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      UnconditionalTwistedFourierCert N χ) :
    _root_.RiemannHypothesis ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ = 1 → s ≠ 1) → χ.LFunction s ≠ 0) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) := by
  have hGlobal := globalGTOMSpectralBridge_of_unconditional_twisted_fourier cert
  exact ⟨
    Statements.riemannHypothesis hGlobal,
    Statements.riemannZeta_eq_zero_re hGlobal,
    fun N _ χ s hs h1 => Statements.LFunction_ne_zero_of_half_lt_re hGlobal χ hs h1,
    fun N _ χ s h0 h1 hz => Statements.LFunction_eq_zero_re hGlobal χ h0 h1 hz,
    fun N _ χ hprim s h0 h1 hz => Statements.LFunction_eq_zero_re_of_isPrimitive hGlobal hprim h0 h1 hz
  ⟩

end GeometricSingularityLoop.AnalyticBridge

end
