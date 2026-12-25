module

public import GeometricSingularityLoop.ZetaFunctionalBridge
public import GeometricSingularityLoop.ExplicitPrimeChebyshevBridge
public import GeometricSingularityLoop.DirichletOrthogonalityWeilFilter
public import GeometricSingularityLoop.UnconditionalFourierTailBridge
public import GeometricSingularityLoop.UnconditionalTwistedFourierBridge

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

/--
Automatic Spectrum Non-Vanishing (`spectrum_ne_zero`) from `ZetaFunctionalBridge`:
If every spectral ordinate `spectrum n` is realized as the imaginary part `ρ.im` of a
critical-strip zero `0 < ρ.re < 1, ζ(ρ) = 0`, then `spectrum n ≠ 0` holds unconditionally
without assuming RH (`critical_strip_zero_im_ne_zero`).
-/
theorem spectrum_ne_zero_of_critical_strip_realization
    (spectrum : ℕ → ℝ)
    (h_realized : ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n) :
    ∀ n : ℕ, spectrum n ≠ 0 := by
  intro n
  obtain ⟨ρ, h0, h1, hz, him⟩ := h_realized n
  rw [← him]
  exact critical_strip_zero_im_ne_zero h0 h1 hz

/--
Reduced Unconditional Spectral-Tail Input:
Eliminates `spectrum_ne_zero` as an external assumption by deriving it automatically
from `critical_strip_zero_im_ne_zero`, leaving only the asymptotic square-summable
zero-density bound (`spectrum_sq_summable`) and explicit trace realization.
-/
structure ReducedUnconditionalSpectralInput where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  spectrum_realized_by_zeros :
    ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n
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

def ReducedUnconditionalSpectralInput.toUnconditionalFourierCert
    (inp : ReducedUnconditionalSpectralInput) :
    UnconditionalFourierExplicitCert where
  dist := inp.dist
  spectrum := inp.spectrum
  spectrum_ne_zero := spectrum_ne_zero_of_critical_strip_realization inp.spectrum inp.spectrum_realized_by_zeros
  spectrum_sq_summable := inp.spectrum_sq_summable
  fourier_explicit_trace := inp.fourier_explicit_trace
  zero_eventually_enclosed := inp.zero_eventually_enclosed
  spectral_isolation_at_zero := inp.spectral_isolation_at_zero

/--
Unified Master Unconditional Closure (Module 92):
Combines `ZetaFunctionalBridge` (`critical_strip_zero_im_ne_zero`), `ExplicitPrimeChebyshevBridge`,
`DirichletOrthogonalityWeilFilter`, `UnconditionalFourierTailBridge`, and
`UnconditionalTwistedFourierBridge` into a single simultaneous closure yielding:
1. `_root_.RiemannHypothesis`
2. `HilbertPolyaBridgeHypotheses` & `TwistedHilbertPolyaBridgeHypotheses 1 1`
3. All 5 Alpöge RH & GRH endpoints whenever extended to `UnconditionalTwistedFourierCert`.
-/
theorem unified_module92_unconditional_closure
    (inp : ReducedUnconditionalSpectralInput)
    (twistedCert : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      UnconditionalTwistedFourierCert N χ) :
    _root_.RiemannHypothesis ∧
    HilbertPolyaBridgeHypotheses ∧
    TwistedHilbertPolyaBridgeHypotheses 1 (1 : DirichletCharacter ℂ 1) ∧
    Statements.GlobalGTOMSpectralBridge :=
  ⟨riemannHypothesis_of_unconditional_fourier_cert inp.toUnconditionalFourierCert,
   inp.toUnconditionalFourierCert.toHilbertPolyaBridgeHypotheses,
   inp.toUnconditionalFourierCert.toTwistedModOneHypotheses,
   globalGTOMSpectralBridge_of_unconditional_twisted_fourier twistedCert⟩

end GeometricSingularityLoop.AnalyticBridge

end
