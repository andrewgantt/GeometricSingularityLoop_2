module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import GeometricSingularityLoop.DyadicZeroDensitySummability

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

structure RiemannVonMangoldtCountingBound (spectrum : ℕ → ℝ) where
  C_rvm : ℝ
  hC_pos : 0 < C_rvm
  counting_bound : ∀ n : ℕ, ((n + 2 : ℝ)) ≤ C_rvm * (|spectrum n| ^ ((4 : ℝ) / 3))

noncomputable def RiemannVonMangoldtCountingBound.toOrdinalGrowthLowerBound
    {spectrum : ℕ → ℝ} (h : RiemannVonMangoldtCountingBound spectrum) :
    OrdinalGrowthLowerBound spectrum where
  c := (1 / h.C_rvm) ^ ((3 : ℝ) / 4)
  hc := Real.rpow_pos_of_pos (one_div_pos.mpr h.hC_pos) _
  α := (3 : ℝ) / 4
  hα := by norm_num
  bound n := by
    have hC : 0 < h.C_rvm := h.hC_pos
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have h_cnt := h.counting_bound n
    have h_spec_nonneg : 0 ≤ |spectrum n| := abs_nonneg (spectrum n)
    have h_div : (1 / h.C_rvm) * (n + 2 : ℝ) ≤ |spectrum n| ^ ((4 : ℝ) / 3) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hC]
      linarith
    have h_rpow : ((1 / h.C_rvm) * (n + 2 : ℝ)) ^ ((3 : ℝ) / 4) ≤
        (|spectrum n| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h_div (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h_rpow
    rw [← Real.rpow_mul h_spec_nonneg] at h_rpow
    norm_num at h_rpow
    simpa [one_div] using h_rpow

theorem riemannHypothesis_of_rvm_counting_bound
    (dist : AsymptoticWeilDistribution)
    (spectrum : ℕ → ℝ)
    (h_realized : ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n)
    (h_rvm : RiemannVonMangoldtCountingBound spectrum)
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
  riemannHypothesis_of_zero_density_spectral_input {
    dist := dist
    spectrum := spectrum
    spectrum_realized_by_zeros := h_realized
    ordinal_growth := h_rvm.toOrdinalGrowthLowerBound
    fourier_explicit_trace := h_trace
    zero_eventually_enclosed := h_encl
    spectral_isolation_at_zero := h_iso
  }

end GeometricSingularityLoop.AnalyticBridge

end
