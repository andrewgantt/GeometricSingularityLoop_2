module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.TopologicalIndex

def fredholmIndex (dim_ker dim_coker : ℕ) : ℤ := (dim_ker : ℤ) - (dim_coker : ℤ)
def bulkBoundaryModeCount (C_left C_right : ℤ) : ℤ := C_right - C_left

theorem mod38_fredholm_index_homotopy_invariant (dim_ker dim_coker k : ℕ) :
    fredholmIndex (dim_ker + k) (dim_coker + k) = fredholmIndex dim_ker dim_coker := by
  unfold fredholmIndex; push_cast; ring

theorem mod38_bulk_boundary_cocycle (C₁ C₂ C₃ : ℤ) :
    bulkBoundaryModeCount C₁ C₂ + bulkBoundaryModeCount C₂ C₃ = bulkBoundaryModeCount C₁ C₃ := by
  unfold bulkBoundaryModeCount; ring

end GeometricSingularityLoop.TopologicalIndex

end
