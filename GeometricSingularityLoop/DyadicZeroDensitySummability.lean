module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GeometricSingularityLoop.UnconditionalSpectralTailAssembly

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

/--
Unconditional Ordinal Growth Bound (Inverse Riemann–von Mangoldt Density):
Captures the unconditional counting lower bound `c * ((n + 2 : ℝ) ^ α) ≤ |spectrum n|`
for any `α > 1 / 2` (in particular, `|γ_n| ≫ n / log n ≫ n^(3/4)` from `N(T) ≤ C T log T`),
without assuming `RiemannHypothesis`.
-/
structure OrdinalGrowthLowerBound (spectrum : ℕ → ℝ) where
  c : ℝ
  hc : 0 < c
  α : ℝ
  hα : (1 / 2 : ℝ) < α
  bound : ∀ n : ℕ, c * ((n + 2 : ℝ) ^ α) ≤ |spectrum n|

/--
Bridge Theorem (Module 93): Discharges `spectrum_sq_summable` (`∑ γ_n⁻² < ∞`)
unconditionally from `OrdinalGrowthLowerBound spectrum`.
-/
theorem summable_inv_sq_of_ordinal_growth
    {spectrum : ℕ → ℝ} (h : OrdinalGrowthLowerBound spectrum) :
    Summable (fun n : ℕ => 1 / (spectrum n) ^ 2) := by
  have h2α : 1 < 2 * h.α := by linarith [h.hα]
  have hp_base : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (2 * h.α)) :=
    Real.summable_one_div_nat_rpow.mpr h2α
  have hp_shift : Summable (fun n : ℕ => (1 / h.c ^ 2) * (1 / ((n + 2 : ℕ) : ℝ) ^ (2 * h.α))) :=
    ((summable_nat_add_iff 2).mpr hp_base).mul_left (1 / h.c ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp_shift
  have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast Nat.succ_pos (n + 1)
  have h_growth : h.c * (((n + 2 : ℕ) : ℝ) ^ h.α) ≤ |spectrum n| := by
    simpa [Nat.cast_add] using h.bound n
  have h_lhs_pos : 0 < h.c * (((n + 2 : ℕ) : ℝ) ^ h.α) :=
    mul_pos h.hc (Real.rpow_pos_of_pos hn_pos h.α)
  have h_sq : (h.c * (((n + 2 : ℕ) : ℝ) ^ h.α)) ^ 2 ≤ (spectrum n) ^ 2 := by
    have h1 : (h.c * (((n + 2 : ℕ) : ℝ) ^ h.α)) ^ 2 ≤ |spectrum n| ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h_lhs_pos) h_growth 2
    simpa [sq_abs] using h1
  have h_rpow_sq : (((n + 2 : ℕ) : ℝ) ^ h.α) ^ 2 = ((n + 2 : ℕ) : ℝ) ^ (2 * h.α) := by
    rw [← Real.rpow_natCast (((n + 2 : ℕ) : ℝ) ^ h.α) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
    ring_nf
  have h_eq : (1 / h.c ^ 2) * (1 / ((n + 2 : ℕ) : ℝ) ^ (2 * h.α)) =
      1 / (h.c * (((n + 2 : ℕ) : ℝ) ^ h.α)) ^ 2 := by
    rw [← h_rpow_sq]
    field_simp [ne_of_gt h.hc, ne_of_gt (Real.rpow_pos_of_pos hn_pos h.α)]
  rw [h_eq]
  exact one_div_le_one_div_of_le (sq_pos_of_pos h_lhs_pos) h_sq

/--
Zero-Density Spectral Input (Module 93):
Replaces `spectrum_sq_summable` with the concrete `OrdinalGrowthLowerBound spectrum`
derived from the unconditional Riemann–von Mangoldt zero-counting bound.
-/
structure ZeroDensitySpectralInput where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  spectrum_realized_by_zeros :
    ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n
  ordinal_growth : OrdinalGrowthLowerBound spectrum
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

def ZeroDensitySpectralInput.toReducedInput
    (z : ZeroDensitySpectralInput) :
    ReducedUnconditionalSpectralInput where
  dist := z.dist
  spectrum := z.spectrum
  spectrum_realized_by_zeros := z.spectrum_realized_by_zeros
  spectrum_sq_summable := summable_inv_sq_of_ordinal_growth z.ordinal_growth
  fourier_explicit_trace := z.fourier_explicit_trace
  zero_eventually_enclosed := z.zero_eventually_enclosed
  spectral_isolation_at_zero := z.spectral_isolation_at_zero

theorem riemannHypothesis_of_zero_density_spectral_input
    (z : ZeroDensitySpectralInput) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_unconditional_fourier_cert z.toReducedInput.toUnconditionalFourierCert

end GeometricSingularityLoop.AnalyticBridge

end
