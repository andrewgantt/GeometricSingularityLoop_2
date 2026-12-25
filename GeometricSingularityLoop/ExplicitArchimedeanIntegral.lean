module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GeometricSingularityLoop.LoopMellinTransform

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory

/-- **Symmetric Pole Contribution (`f̂(I/2) + f̂(-I/2)`):** -/
noncomputable def weilPoleContribution (f : ℝ → ℂ) : ℂ :=
  loopMellinFourierTransform f (Complex.I / 2) +
    loopMellinFourierTransform f (-Complex.I / 2)

/-- **Archimedean Hyperbolic Kernel (`1 / (2 * Real.cosh (u / 2))`):** -/
noncomputable def archimedeanCoshKernel (u : ℝ) : ℝ :=
  1 / (2 * Real.cosh (u / 2))

/-- **Archimedean Digamma Density Integral (`W_∞(f)`):** -/
noncomputable def archimedeanDensityIntegral (f : ℝ → ℂ) : ℂ :=
  -(f 0) * (Real.log Real.pi : ℂ) -
    ∫ u : ℝ, (f u - f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
      (archimedeanCoshKernel u : ℂ)

/-- **Total Archimedean + Pole Contribution:** -/
noncomputable def explicitArchimedeanTrace (f : ℝ → ℂ) : ℂ :=
  weilPoleContribution f + archimedeanDensityIntegral f

end GeometricSingularityLoop
