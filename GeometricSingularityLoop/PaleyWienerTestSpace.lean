module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import GeometricSingularityLoop.GuinandWeilContour
public import GeometricSingularityLoop.LoopMellinTransform

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set
open scoped ContDiff

/-- **Compactly Supported Smooth Test Function (`C_c^∞([-A, A])`):** -/
structure PaleyWienerTestFunction where
  f : ℝ → ℂ
  A : ℝ
  hA : 0 < A
  smooth : ContDiff ℝ ∞ f
  support_subset : ∀ u : ℝ, A < |u| → f u = 0

/-- Outside `[-A, A]`, `pw.f` vanishes identically. -/
theorem PaleyWienerTestFunction.eq_zero_of_not_mem_Icc
    (pw : PaleyWienerTestFunction) {u : ℝ} (hu : u ∉ Icc (-pw.A) pw.A) :
    pw.f u = 0 := by
  apply pw.support_subset
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hlt | hgt
  · rw [abs_of_neg (by linarith [pw.hA])]
    linarith
  · rw [abs_of_pos (by linarith [pw.hA])]
    exact hgt

/-- `pw.f` vanishes at the boundary points `-pw.A` and `pw.A` by continuity. -/
theorem PaleyWienerTestFunction.eq_zero_at_neg_A
    (pw : PaleyWienerTestFunction) : pw.f (-pw.A) = 0 := by
  have hcont : ContinuousAt pw.f (-pw.A) := pw.smooth.continuous.continuousAt
  have hev : ∀ᶠ x in nhdsWithin (-pw.A) (Iio (-pw.A)), pw.f x = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pw.eq_zero_of_not_mem_Icc (fun hmem => not_lt.mpr hmem.1 hx)
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem PaleyWienerTestFunction.eq_zero_at_A
    (pw : PaleyWienerTestFunction) : pw.f pw.A = 0 := by
  have hcont : ContinuousAt pw.f pw.A := pw.smooth.continuous.continuousAt
  have hev : ∀ᶠ x in nhdsWithin pw.A (Ioi pw.A), pw.f x = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pw.eq_zero_of_not_mem_Icc (fun hmem => not_lt.mpr hmem.2 hx)
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

/-- Differentiating a `PaleyWienerTestFunction` yields another `PaleyWienerTestFunction`
with the exact same support radius `A`. -/
noncomputable def PaleyWienerTestFunction.deriv
    (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := _root_.deriv pw.f
  A := pw.A
  hA := pw.hA
  smooth := by
    have hfderiv : ContDiff ℝ ∞ (fderiv ℝ pw.f) :=
      pw.smooth.fderiv_right (m := ∞) (by simp)
    have heq : _root_.deriv pw.f = fun x => fderiv ℝ pw.f x 1 := rfl
    rw [heq]
    exact hfderiv.clm_apply contDiff_const
  support_subset := by
    intro u hu
    have hopen : IsOpen {x : ℝ | pw.A < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : pw.f =ᶠ[nhds u] 0 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hu) fun x hx => pw.support_subset x hx
    rw [hev.deriv_eq]
    simp

/-- Derivative of the bilateral kernel `u ↦ exp(I * z * u)`. -/
theorem hasDerivAt_fourierKernel (z : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * z * (x : ℂ)))
      ((Complex.I * z) * Complex.exp (Complex.I * z * (u : ℂ))) u := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => Complex.I * z * (x : ℂ)) (Complex.I * z * 1) u :=
    h1.const_mul (Complex.I * z)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.cexp

/-- Restricting `loopMellinFourierTransform pw.f z` to the compact interval `[-A, A]`. -/
theorem loopMellinFourierTransform_eq_intervalIntegral
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform pw.f z =
      ∫ u in (-pw.A)..pw.A, pw.f u * Complex.exp (Complex.I * z * (u : ℂ)) := by
  unfold loopMellinFourierTransform
  rw [intervalIntegral.integral_of_le (by linarith [pw.hA])]
  symm
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  by_cases hnegA : u = -pw.A
  · subst hnegA; simp [pw.eq_zero_at_neg_A]
  · have hnotIcc : u ∉ Icc (-pw.A) pw.A := by
      rintro ⟨h1, h2⟩
      exact hu ⟨lt_of_le_of_ne h1 (Ne.symm hnegA), h2⟩
    simp [pw.eq_zero_of_not_mem_Icc hnotIcc]

/-- **Single-Step Integration by Parts (`f̂(z) = -(I * z)⁻¹ * (f')̂(z)`):** -/
theorem loopMellinFourierTransform_ibp_step
    (pw : PaleyWienerTestFunction) {z : ℂ} (hz : z ≠ 0) :
    loopMellinFourierTransform pw.f z =
      -(Complex.I * z)⁻¹ * loopMellinFourierTransform pw.deriv.f z := by
  have hIz : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  rw [loopMellinFourierTransform_eq_intervalIntegral pw z,
      loopMellinFourierTransform_eq_intervalIntegral pw.deriv z]
  let E : ℝ → ℂ := fun u => Complex.exp (Complex.I * z * (u : ℂ))
  let G : ℝ → ℂ := fun u => (Complex.I * z)⁻¹ * E u
  have hG_deriv : ∀ u ∈ uIcc (-pw.A) pw.A, HasDerivAt G (E u) u := by
    intro u _
    have hE := hasDerivAt_fourierKernel z u
    convert hE.const_mul (Complex.I * z)⁻¹ using 1
    dsimp [E]
    field_simp [hIz]
  have hf_deriv : ∀ u ∈ uIcc (-pw.A) pw.A, HasDerivAt pw.f (_root_.deriv pw.f u) u := by
    intro u _
    exact (pw.smooth.differentiable (by simp) u).hasDerivAt
  have hint_f' : IntervalIntegrable (_root_.deriv pw.f) volume (-pw.A) pw.A :=
    pw.deriv.smooth.continuous.intervalIntegrable _ _
  have hint_E : IntervalIntegrable E volume (-pw.A) pw.A :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hf_deriv hG_deriv hint_f' hint_E
  rw [hibp, pw.eq_zero_at_A, pw.eq_zero_at_neg_A]
  simp only [zero_mul, sub_self, zero_sub]
  have hpull :
      (∫ u in (-pw.A)..pw.A, _root_.deriv pw.f u * G u) =
      (Complex.I * z)⁻¹ * ∫ u in (-pw.A)..pw.A, _root_.deriv pw.f u * E u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; simp only [G]; ring
  rw [hpull]
  change -((Complex.I * z)⁻¹ * ∫ u in (-pw.A)..pw.A, pw.deriv.f u * E u) =
    -(Complex.I * z)⁻¹ * ∫ u in (-pw.A)..pw.A, pw.deriv.f u * E u
  ring

/-- **Iterated Integration by Parts (`k`-fold Super-Polynomial Decay):** -/
theorem loopMellinFourierTransform_ibp_iter
    (pw : PaleyWienerTestFunction) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    loopMellinFourierTransform pw.f z =
      (-(Complex.I * z)⁻¹) ^ k *
        loopMellinFourierTransform (Nat.iterate PaleyWienerTestFunction.deriv k pw).f z := by
  induction k generalizing pw with
  | zero => simp
  | succ k ih =>
    rw [loopMellinFourierTransform_ibp_step pw hz, ih pw.deriv, pow_succ', mul_assoc]
    rfl

/-- **Norm Identity for `k`-fold Integration by Parts (`‖f̂(z)‖ = ‖z‖⁻¹^k * ‖(f^(k))̂(z)‖`):** -/
theorem norm_loopMellinFourierTransform_ibp_iter
    (pw : PaleyWienerTestFunction) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    ‖loopMellinFourierTransform pw.f z‖ =
      ‖z‖⁻¹ ^ k *
        ‖loopMellinFourierTransform (Nat.iterate PaleyWienerTestFunction.deriv k pw).f z‖ := by
  rw [loopMellinFourierTransform_ibp_iter pw hz k, norm_mul, norm_pow, norm_neg, norm_inv,
      norm_mul, Complex.norm_I, one_mul]

end GeometricSingularityLoop
