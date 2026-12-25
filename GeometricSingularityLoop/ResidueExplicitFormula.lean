module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import GeometricSingularityLoop.GuinandWeilContour

@[expose] public section

namespace GeometricSingularityLoop

open Complex BigOperators

noncomputable def finiteZeroSpectralSum (f : ℝ → ℂ) (Z : Finset ℂ) : ℂ :=
  ∑ ρ ∈ Z, loopMellinFourierTransform f (criticalStripToSpectral ρ)

structure BoxEnclosedZeroSet (box : GuinandWeilBox) where
  zeros : Finset ℂ
  mem_interior : ∀ ρ ∈ zeros, box.InInterior ρ
  in_critical_strip : ∀ ρ ∈ zeros, 0 < ρ.re ∧ ρ.re < 1
  is_zeta_zero : ∀ ρ ∈ zeros, riemannZeta ρ = 0

structure TruncatedResidueFormula (box : GuinandWeilBox) where
  zeroSet : BoxEnclosedZeroSet box
  horizontalError : (ℝ → ℂ) → ℂ
  residue_balance :
    ∀ f : ℝ → ℂ,
      finiteZeroSpectralSum f zeroSet.zeros + horizontalError f =
        explicitArchimedeanTrace f - explicitPrimeOrbitTrace f

end GeometricSingularityLoop
