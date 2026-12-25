module

public import GeometricSingularityLoop.ExplicitWeilMaster
public import GeometricSingularityLoop.CompetitiveConjectureMaster
public import GeometricSingularityLoop.UnifiedSingularityLoopRH
public import GeometricSingularityLoop.DirichletSingularityLoopGRH

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

structure UnconditionalFourierExplicitCert where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  spectrum_ne_zero : ∀ n : ℕ, spectrum n ≠ 0
  spectrum_sq_summable : Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)
  fourier_explicit_trace :
    ∀ f : ℝ → ℂ,
      realSpectrumTrace spectrum f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f
  zero_eventually_enclosed :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros
  spectral_isolation_at_zero :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Filter.Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          Filter.atTop
          (nhds (realSpectrumTrace spectrum f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)

noncomputable def UnconditionalFourierExplicitCert.toSquareSummableRealization
    (cert : UnconditionalFourierExplicitCert) :
    SquareSummableWeilMasterRealization where
  dist := cert.dist
  spectrum := cert.spectrum
  spectrum_ne_zero := cert.spectrum_ne_zero
  spectrum_sq_summable := cert.spectrum_sq_summable
  spectralTrace := realSpectrumTrace cert.spectrum
  trace_formula_holds := cert.fourier_explicit_trace
  zero_eventually_enclosed := cert.zero_eventually_enclosed
  spectral_isolation_at_zero := cert.spectral_isolation_at_zero

noncomputable def toSquareSummableOfUnconditionalTail
    (m : ExplicitWeilMasterRealization)
    (h_ne_zero : ∀ n : ℕ, m.spectrum n ≠ 0)
    (h_sq_summable : Summable (fun n : ℕ => 1 / (m.spectrum n) ^ 2)) :
    SquareSummableWeilMasterRealization where
  dist := m.dist
  spectrum := m.spectrum
  spectrum_ne_zero := h_ne_zero
  spectrum_sq_summable := h_sq_summable
  spectralTrace := m.spectralTrace
  trace_formula_holds := m.trace_formula_holds
  zero_eventually_enclosed := m.zero_eventually_enclosed
  spectral_isolation_at_zero := m.spectral_isolation_at_zero

noncomputable def UnconditionalFourierExplicitCert.toRvmMasterSuite
    (cert : UnconditionalFourierExplicitCert)
    (hsummable : ∀ c : WeilConvolutionAlgebraCert,
      Summable (fun n : ℕ =>
        loopMellinFourierTransform (weilSelfConvolution c.f) (cert.spectrum n : ℂ)))
    (bombieriLagarias : BombieriLagariasWeilLiBridge)
    (hW_match : bombieriLagarias.W = realSpectrumTrace cert.spectrum) :
    RiemannVonMangoldtMasterSuite :=
  (cert.toSquareSummableRealization).toRvmMasterSuite
    rfl
    hsummable
    bombieriLagarias
    hW_match

theorem riemannHypothesis_of_unconditional_fourier_cert
    (cert : UnconditionalFourierExplicitCert) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_square_summable_weil_master cert.toSquareSummableRealization

theorem riemannHypothesis_of_weil_master_and_unconditional_tail
    (m : ExplicitWeilMasterRealization)
    (h_ne_zero : ∀ n : ℕ, m.spectrum n ≠ 0)
    (h_sq_summable : Summable (fun n : ℕ => 1 / (m.spectrum n) ^ 2)) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_square_summable_weil_master
    (toSquareSummableOfUnconditionalTail m h_ne_zero h_sq_summable)

theorem UnconditionalFourierExplicitCert.toHilbertPolyaBridgeHypotheses
    (cert : UnconditionalFourierExplicitCert) :
    HilbertPolyaBridgeHypotheses where
  critical_strip_zero_on_line s hs0 hs1 hz :=
    riemannHypothesis_of_unconditional_fourier_cert cert s hz
      (by rintro ⟨n, rfl⟩; norm_num at hs0; linarith)
      (by rintro rfl; norm_num at hs1)

theorem toHilbertPolyaBridgeHypothesesOfWeilMaster
    (m : ExplicitWeilMasterRealization)
    (h_ne_zero : ∀ n : ℕ, m.spectrum n ≠ 0)
    (h_sq_summable : Summable (fun n : ℕ => 1 / (m.spectrum n) ^ 2)) :
    HilbertPolyaBridgeHypotheses where
  critical_strip_zero_on_line s hs0 hs1 hz :=
    riemannHypothesis_of_weil_master_and_unconditional_tail m h_ne_zero h_sq_summable s hz
      (by rintro ⟨n, rfl⟩; norm_num at hs0; linarith)
      (by rintro rfl; norm_num at hs1)

theorem UnconditionalFourierExplicitCert.toTwistedModOneHypotheses
    (cert : UnconditionalFourierExplicitCert) :
    TwistedHilbertPolyaBridgeHypotheses 1 (1 : DirichletCharacter ℂ 1) where
  critical_strip_zero_on_line s hs0 hs1 hz := by
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (cert.toHilbertPolyaBridgeHypotheses).critical_strip_zero_on_line s hs0 hs1 hz

theorem toTwistedModOneHypothesesOfWeilMaster
    (m : ExplicitWeilMasterRealization)
    (h_ne_zero : ∀ n : ℕ, m.spectrum n ≠ 0)
    (h_sq_summable : Summable (fun n : ℕ => 1 / (m.spectrum n) ^ 2)) :
    TwistedHilbertPolyaBridgeHypotheses 1 (1 : DirichletCharacter ℂ 1) where
  critical_strip_zero_on_line s hs0 hs1 hz := by
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (toHilbertPolyaBridgeHypothesesOfWeilMaster m h_ne_zero h_sq_summable).critical_strip_zero_on_line s hs0 hs1 hz

end GeometricSingularityLoop.AnalyticBridge

end
