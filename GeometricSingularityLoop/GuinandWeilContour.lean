module

public import Mathlib.Analysis.Complex.Basic
public import GeometricSingularityLoop.ZetaFunctionalBridge
public import GeometricSingularityLoop.GlobalEulerProduct
public import GeometricSingularityLoop.ArchimedeanTraceBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Symmetric Guinand–Weil Critical-Strip Contour Box (`[1/2 - σ₀, 1/2 + σ₀] × [-T, T]`):** -/
structure GuinandWeilBox where
  σ₀ : ℝ
  T : ℝ
  hσ₀ : 1 / 2 < σ₀
  hT : 0 < T

noncomputable def GuinandWeilBox.leftRe (box : GuinandWeilBox) : ℝ := 1 / 2 - box.σ₀
noncomputable def GuinandWeilBox.rightRe (box : GuinandWeilBox) : ℝ := 1 / 2 + box.σ₀

def GuinandWeilBox.InInterior (box : GuinandWeilBox) (s : ℂ) : Prop :=
  box.leftRe < s.re ∧ s.re < box.rightRe ∧ -box.T < s.im ∧ s.im < box.T

end GeometricSingularityLoop
