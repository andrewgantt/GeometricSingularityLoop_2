module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import GeometricSingularityLoop.PaleyWienerTestSpace

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set

/-- **Spectral Imaginary Part on `GuinandWeilBox` (`(criticalStripToSpectral s).im = -(s.re - 1/2)`):** -/
theorem criticalStripToSpectral_im (s : ℂ) :
    (criticalStripToSpectral s).im = -(s.re - 1 / 2) := by
  unfold criticalStripToSpectral
  rw [div_I]
  simp

/-- **Spectral Real Part on `GuinandWeilBox` (`(criticalStripToSpectral s).re = s.im`):** -/
theorem criticalStripToSpectral_re (s : ℂ) :
    (criticalStripToSpectral s).re = s.im := by
  unfold criticalStripToSpectral
  rw [div_I]
  simp

/-- Inside the vertical strip `|s.re - 1/2| ≤ σ₀`, we have `|(criticalStripToSpectral s).im| ≤ σ₀`. -/
theorem abs_criticalStripToSpectral_im_le
    {s : ℂ} {σ₀ : ℝ} (hre : |s.re - 1 / 2| ≤ σ₀) :
    |(criticalStripToSpectral s).im| ≤ σ₀ := by
  rw [criticalStripToSpectral_im, abs_neg]
  exact hre

/-- On the horizontal lines `|s.im| = T` (`T > 0`), `T ≤ ‖criticalStripToSpectral s‖`
and `criticalStripToSpectral s ≠ 0`. -/
theorem norm_criticalStripToSpectral_ge_of_abs_im
    {s : ℂ} {T : ℝ} (hT : 0 < T) (him : |s.im| = T) :
    T ≤ ‖criticalStripToSpectral s‖ ∧ criticalStripToSpectral s ≠ 0 := by
  have h1 : T ≤ ‖criticalStripToSpectral s‖ := by
    calc T = |s.im| := him.symm
      _ = |(criticalStripToSpectral s).re| := by rw [criticalStripToSpectral_re]
      _ ≤ ‖criticalStripToSpectral s‖ := Complex.abs_re_le_norm _
  refine ⟨h1, ?_⟩
  intro hz
  rw [hz, norm_zero] at h1
  linarith

/-- **Pointwise Exponential Kernel Bound in the Strip (`‖exp(I * z * u)‖ ≤ exp(σ₀ * A)`):** -/
theorem norm_fourierKernel_le_of_strip
    {z : ℂ} {σ₀ A u : ℝ} (hz : |z.im| ≤ σ₀) (hu : |u| ≤ A) :
    ‖Complex.exp (Complex.I * z * (u : ℂ))‖ ≤ Real.exp (σ₀ * A) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.I * z * (u : ℂ)).re = -z.im * u := by
    simp [Complex.mul_re]
  rw [hre]
  have habs : |-z.im * u| ≤ σ₀ * A := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hz hu (abs_nonneg u) (le_trans (abs_nonneg _) hz)
  exact le_trans (le_abs_self _) habs

/-- **Uniform Strip Bound on `loopMellinFourierTransform pw.f z` (`‖f̂(z)‖ ≤ exp(σ₀ * A) * ∫_{-A}^A ‖f(u)‖ du`):** -/
theorem norm_loopMellinFourierTransform_le_of_strip
    (pw : PaleyWienerTestFunction) {z : ℂ} {σ₀ : ℝ} (hz : |z.im| ≤ σ₀) :
    ‖loopMellinFourierTransform pw.f z‖ ≤
      Real.exp (σ₀ * pw.A) * ∫ u in (-pw.A)..pw.A, ‖pw.f u‖ := by
  rw [loopMellinFourierTransform_eq_intervalIntegral]
  have hle : -pw.A ≤ pw.A := by linarith [pw.hA]
  calc ‖∫ u in (-pw.A)..pw.A, pw.f u * Complex.exp (Complex.I * z * (u : ℂ))‖
      ≤ ∫ u in (-pw.A)..pw.A, ‖pw.f u * Complex.exp (Complex.I * z * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ u in (-pw.A)..pw.A, ‖pw.f u‖ * Real.exp (σ₀ * pw.A) := by
        refine intervalIntegral.integral_mono_on hle ?_ ?_ fun u hu => ?_
        · exact ((pw.smooth.continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).norm).intervalIntegrable _ _
        · exact (pw.smooth.continuous.norm.mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply norm_fourierKernel_le_of_strip hz
          exact abs_le.mpr hu
    _ = Real.exp (σ₀ * pw.A) * ∫ u in (-pw.A)..pw.A, ‖pw.f u‖ := by
        rw [intervalIntegral.integral_mul_const, mul_comm]

/-- **`k`-th Derivative $L^1$ Norm Constant (`C_k(pw, σ₀) = exp(σ₀ * A) * ∫_{-A}^A ‖f^(k)(u)‖ du`):** -/
noncomputable def PaleyWienerTestFunction.stripDecayConst
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (σ₀ * pw.A) *
    ∫ u in (-pw.A)..pw.A, ‖(Nat.iterate PaleyWienerTestFunction.deriv k pw).f u‖

theorem PaleyWienerTestFunction.stripDecayConst_nonneg
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) (k : ℕ) :
    0 ≤ pw.stripDecayConst σ₀ k := by
  unfold PaleyWienerTestFunction.stripDecayConst
  apply mul_nonneg (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg (by linarith [pw.hA]) fun u _ => norm_nonneg _

/-- **`k`-th Derivative Support Radius Invariance (`(deriv^[k] pw).A = pw.A`):** -/
theorem PaleyWienerTestFunction.iterate_deriv_A
    (pw : PaleyWienerTestFunction) (k : ℕ) :
    (Nat.iterate PaleyWienerTestFunction.deriv k pw).A = pw.A := by
  induction k generalizing pw with
  | zero => rfl
  | succ k ih =>
    change (Nat.iterate PaleyWienerTestFunction.deriv k pw.deriv).A = pw.A
    rw [ih pw.deriv]
    rfl

/-- **Master Horizontal Segment Decay Bound (`‖f̂(criticalStripToSpectral s)‖ ≤ C_k * T⁻¹^k`):**
On the horizontal segments `|s.im| = T > 0` inside the vertical strip `|s.re - 1/2| ≤ σ₀`,
the bilateral Mellin–Fourier transform decays like `T⁻¹ ^ k` for every `k : ℕ`. -/
theorem norm_loopMellinFourierTransform_horizontal_decay
    (pw : PaleyWienerTestFunction) {s : ℂ} {σ₀ T : ℝ}
    (hT : 0 < T) (hre : |s.re - 1 / 2| ≤ σ₀) (him : |s.im| = T) (k : ℕ) :
    ‖loopMellinFourierTransform pw.f (criticalStripToSpectral s)‖ ≤
      pw.stripDecayConst σ₀ k * T⁻¹ ^ k := by
  obtain ⟨hnormT, hz_ne⟩ := norm_criticalStripToSpectral_ge_of_abs_im hT him
  rw [norm_loopMellinFourierTransform_ibp_iter pw hz_ne k]
  have hinv_le : ‖criticalStripToSpectral s‖⁻¹ ^ k ≤ T⁻¹ ^ k := by
    gcongr
  have hderiv_bound :
      ‖loopMellinFourierTransform (Nat.iterate PaleyWienerTestFunction.deriv k pw).f
        (criticalStripToSpectral s)‖ ≤ pw.stripDecayConst σ₀ k := by
    have hb := norm_loopMellinFourierTransform_le_of_strip
      (Nat.iterate PaleyWienerTestFunction.deriv k pw)
      (abs_criticalStripToSpectral_im_le hre)
    unfold PaleyWienerTestFunction.stripDecayConst
    rw [pw.iterate_deriv_A k] at hb
    exact hb
  calc ‖criticalStripToSpectral s‖⁻¹ ^ k *
        ‖loopMellinFourierTransform (Nat.iterate PaleyWienerTestFunction.deriv k pw).f
          (criticalStripToSpectral s)‖
      ≤ T⁻¹ ^ k * pw.stripDecayConst σ₀ k := by
        exact mul_le_mul hinv_le hderiv_bound (norm_nonneg _) (by positivity)
    _ = pw.stripDecayConst σ₀ k * T⁻¹ ^ k := by ring

end GeometricSingularityLoop
