module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import GeometricSingularityLoop.ResidueExplicitFormula

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology

structure AsymptoticWeilDistribution where
  box : ℕ → GuinandWeilBox
  residue : ∀ k : ℕ, TruncatedResidueFormula (box k)
  horizontal_error_tendsto_zero :
    ∀ f : ℝ → ℂ,
      Tendsto (fun k : ℕ => (residue k).horizontalError f) atTop (𝓝 0)

theorem AsymptoticWeilDistribution.tendsto_finiteZeroSpectralSum
    (dist : AsymptoticWeilDistribution) (f : ℝ → ℂ) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace f - explicitPrimeOrbitTrace f)) := by
  have h_eq :
      (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros) =
      (fun k : ℕ =>
        (explicitArchimedeanTrace f - explicitPrimeOrbitTrace f) -
          (dist.residue k).horizontalError f) := by
    ext k
    have hbal := (dist.residue k).residue_balance f
    linear_combination hbal
  rw [h_eq]
  have h_const :
      Tendsto
        (fun _ : ℕ => explicitArchimedeanTrace f - explicitPrimeOrbitTrace f)
        atTop
        (𝓝 (explicitArchimedeanTrace f - explicitPrimeOrbitTrace f)) :=
    tendsto_const_nhds
  simpa using h_const.sub (dist.horizontal_error_tendsto_zero f)

end GeometricSingularityLoop
