module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import GeometricSingularityLoop.ExplicitArchimedeanIntegral
public import GeometricSingularityLoop.WeilPrimeOrbitTrace

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Explicit Prime-Orbit Trace Sum (`∑_{p prime} ∑_{m ≥ 1} weilPrimePowerTerm f p m`):** -/
noncomputable def explicitPrimeOrbitTrace (f : ℝ → ℂ) : ℂ :=
  ∑' (p : {p : ℕ // p.Prime}), ∑' (m : ℕ), weilPrimePowerTerm f p.1 (m + 1)

/-- **Archimedean-Anchored Trace Realization:** -/
structure ArchimedeanTraceAnchoredRealization where
  spectrum : ℕ → ℝ
  detReg : ℂ → ℂ
  detReg_eq_zero_iff :
    ∀ z : ℂ, detReg z = 0 ↔ ∃ n : ℕ, z = (spectrum n : ℂ)
  spectralTrace : (ℝ → ℂ) → ℂ
  trace_formula_holds :
    ∀ f : ℝ → ℂ,
      spectralTrace f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f
  xi_determinant_zero_of_trace :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      detReg ((s - (1 / 2 : ℂ)) / Complex.I) = 0

noncomputable def ArchimedeanTraceAnchoredRealization.toGutzwillerWeil
    (r : ArchimedeanTraceAnchoredRealization) :
    GutzwillerWeilTraceRealization where
  spectrum := r.spectrum
  detReg := r.detReg
  detReg_eq_zero_iff := r.detReg_eq_zero_iff
  spectralTrace := r.spectralTrace
  primeOrbitTrace := explicitPrimeOrbitTrace
  archimedeanTrace := explicitArchimedeanTrace
  trace_formula_holds := r.trace_formula_holds
  xi_determinant_zero_of_trace := r.xi_determinant_zero_of_trace

theorem riemannHypothesis_of_archimedean_trace_anchored
    (r : ArchimedeanTraceAnchoredRealization) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_gutzwiller_weil_trace r.toGutzwillerWeil

end GeometricSingularityLoop
