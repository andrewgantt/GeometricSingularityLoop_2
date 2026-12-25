module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
def osInnerProduct (psi_pos psi_neg kernel : ℝ) : ℝ := kernel * (psi_pos * psi_neg)
theorem mod25_os_reflection_positivity (psi kernel : ℝ) (h_kernel : 0 ≤ kernel) :
    0 ≤ osInnerProduct psi psi kernel := mul_nonneg h_kernel (mul_self_nonneg psi)
end GeometricSingularityLoop.MaterialsPhysics

end
