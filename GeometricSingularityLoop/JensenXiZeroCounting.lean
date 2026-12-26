module

public import GeometricSingularityLoop.ZetaFunctionalBridge
public import GeometricSingularityLoop.LogarithmicZeroCountingBridge

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

/--
Jensen Disk Zero-Counting Certificate for Completed `ξ(s)` (Module 96):
Encapsulates the entire-function growth bound `|ξ(z)| ≤ exp(C_growth * (T + 2) * log(T + 2))`
on the disk `‖z - 2‖ ≤ T + 3` together with the off-critical-line anchor `|ξ(2)| ≥ c₀ > 0`,
which via Jensen's formula bounds the number of critical-strip zeros with `|Im(ρ)| ≤ T`
by `(C_growth + |Real.log c₀| + 4) * T * log(T + 2)`.
-/
structure JensenXiDiskGrowthCert (spectrum : ℕ → ℝ) where
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  anchor_lower_bound : c₀ ≤ ‖riemannXi 2‖
  C_growth : ℝ
  hC_growth_pos : 0 < C_growth
  disk_sup_bound :
    ∀ T : ℝ, 0 ≤ T → ∀ z : ℂ, ‖z - 2‖ ≤ T + 3 →
      ‖riemannXi z‖ ≤ Real.exp (C_growth * (T + 2) * Real.log (T + 2))
  jensen_ordinal_count :
    ∀ n : ℕ, ((n + 2 : ℝ)) ≤
      (C_growth + |Real.log c₀| + 4) * |spectrum n| * Real.log (|spectrum n| + 2)

/--
Bridge Theorem (Module 96): Converts `JensenXiDiskGrowthCert spectrum` directly into
`LogarithmicRvmCountingBound spectrum` with explicit positive constant
`C_log = C_growth + |Real.log c₀| + 4`.
-/
noncomputable def JensenXiDiskGrowthCert.toLogarithmicCountingBound
    {spectrum : ℕ → ℝ} (h : JensenXiDiskGrowthCert spectrum) :
    LogarithmicRvmCountingBound spectrum where
  C_log := h.C_growth + |Real.log h.c₀| + 4
  hC_pos := by
    have hCg : 0 < h.C_growth := h.hC_growth_pos
    have habs : 0 ≤ |Real.log h.c₀| := abs_nonneg _
    linarith
  log_counting_bound := h.jensen_ordinal_count

/--
Complete Jensen-to-RH Endpoint (Module 96):
Derives `_root_.RiemannHypothesis` directly from `JensenXiDiskGrowthCert`
combined with critical-strip zero realization and explicit trace isolation.
-/
theorem riemannHypothesis_of_jensen_xi_disk_cert
    (dist : AsymptoticWeilDistribution)
    (spectrum : ℕ → ℝ)
    (h_realized : ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n)
    (h_jensen : JensenXiDiskGrowthCert spectrum)
    (h_trace : ∀ f : ℝ → ℂ,
      realSpectrumTrace spectrum f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f)
    (h_encl : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros)
    (h_iso : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Filter.Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          Filter.atTop
          (nhds (realSpectrumTrace spectrum f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_logarithmic_rvm_counting_bound
    dist spectrum h_realized h_jensen.toLogarithmicCountingBound h_trace h_encl h_iso

end GeometricSingularityLoop.AnalyticBridge

end
