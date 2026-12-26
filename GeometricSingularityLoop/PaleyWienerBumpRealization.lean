module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import GeometricSingularityLoop.PaleyWienerConvolutionSmoothness

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff

/-- **Zero Test Function in `PaleyWienerTestFunction`:** -/
noncomputable def PaleyWienerTestFunction.zero (A : ℝ) (hA : 0 < A) :
    PaleyWienerTestFunction where
  f := 0
  A := A
  hA := hA
  smooth := contDiff_const
  support_subset := fun _ _ => rfl

/-- **Complex Scalar Multiplication on `PaleyWienerTestFunction`:** -/
noncomputable def PaleyWienerTestFunction.smul
    (c : ℂ) (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := fun u => c * pw.f u
  A := pw.A
  hA := pw.hA
  smooth := contDiff_const.mul pw.smooth
  support_subset := fun u hu => by simp [pw.support_subset u hu]

/-- **Addition on `PaleyWienerTestFunction` (Support Radius `max A₁ A₂`):** -/
noncomputable def PaleyWienerTestFunction.add
    (pw₁ pw₂ : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := fun u => pw₁.f u + pw₂.f u
  A := max pw₁.A pw₂.A
  hA := lt_of_lt_of_le pw₁.hA (le_max_left _ _)
  smooth := pw₁.smooth.add pw₂.smooth
  support_subset := fun u hu => by
    rw [pw₁.support_subset u (lt_of_le_of_lt (le_max_left _ _) hu),
        pw₂.support_subset u (lt_of_le_of_lt (le_max_right _ _) hu),
        add_zero]

/-- **Translation (`u ↦ f (u - a)`) on `PaleyWienerTestFunction` (Support Radius `A + |a|`):** -/
noncomputable def PaleyWienerTestFunction.shift
    (pw : PaleyWienerTestFunction) (a : ℝ) : PaleyWienerTestFunction where
  f := fun u => pw.f (u - a)
  A := pw.A + |a|
  hA := by linarith [pw.hA, abs_nonneg a]
  smooth := pw.smooth.comp (contDiff_id.sub contDiff_const)
  support_subset := fun u hu => by
    apply pw.support_subset (u - a)
    have htri : |u| ≤ |u - a| + |a| := by
      calc |u| = |(u - a) + a| := by ring_nf
        _ ≤ |u - a| + |a| := abs_add_le _ _
    linarith

/-- **Frequency Modulation (`u ↦ f u * exp (I * freq * u)`) on `PaleyWienerTestFunction`:**
Preserves the exact support radius `pw.A` and shifts the spectral transform by `freq`. -/
noncomputable def PaleyWienerTestFunction.modulate
    (pw : PaleyWienerTestFunction) (freq : ℝ) : PaleyWienerTestFunction where
  f := fun u => pw.f u * Complex.exp (Complex.I * (freq : ℂ) * (u : ℂ))
  A := pw.A
  hA := pw.hA
  smooth := by
    have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp (Complex.I * (freq : ℂ) * (u : ℂ))) :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact pw.smooth.mul hexp
  support_subset := fun u hu => by
    rw [pw.support_subset u hu, zero_mul]

/-- **Translation Shifts Fourier–Mellin Transform by a Phase Factor:**
`(f(· - a))^(z) = exp (I * z * a) * f̂(z)`. -/
theorem loopMellinFourierTransform_shift
    (pw : PaleyWienerTestFunction) (a : ℝ) (z : ℂ) :
    loopMellinFourierTransform (pw.shift a).f z =
      Complex.exp (Complex.I * z * (a : ℂ)) * loopMellinFourierTransform pw.f z := by
  unfold loopMellinFourierTransform PaleyWienerTestFunction.shift
  dsimp only
  have h1 :
      (fun u : ℝ => pw.f (u - a) * Complex.exp (Complex.I * z * (u : ℂ))) =
      fun u : ℝ =>
        Complex.exp (Complex.I * z * (a : ℂ)) *
          (pw.f (u - a) * Complex.exp (Complex.I * z * ((u - a : ℝ) : ℂ))) := by
    ext u
    rw [exp_I_kernel_split z u a]
    ring
  rw [h1, MeasureTheory.integral_const_mul]
  congr 1
  exact MeasureTheory.integral_sub_right_eq_self
    (fun w : ℝ => pw.f w * Complex.exp (Complex.I * z * (w : ℂ))) a

/-- **Modulation Translates the Fourier–Mellin Transform (`(f * e^{i·freq·u})^(z) = f̂(z + freq)`):** -/
theorem loopMellinFourierTransform_modulate
    (pw : PaleyWienerTestFunction) (freq : ℝ) (z : ℂ) :
    loopMellinFourierTransform (pw.modulate freq).f z =
      loopMellinFourierTransform pw.f (z + (freq : ℂ)) := by
  unfold loopMellinFourierTransform PaleyWienerTestFunction.modulate
  dsimp only
  congr 1
  ext u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Linearity of `loopMellinFourierTransform` Under Scalar Multiplication:** -/
theorem loopMellinFourierTransform_smul
    (c : ℂ) (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (pw.smul c).f z =
      c * loopMellinFourierTransform pw.f z := by
  unfold loopMellinFourierTransform PaleyWienerTestFunction.smul
  dsimp only
  have : (fun u : ℝ => c * pw.f u * Complex.exp (Complex.I * z * (u : ℂ))) =
      fun u : ℝ => c * (pw.f u * Complex.exp (Complex.I * z * (u : ℂ))) := by
    ext u; ring
  rw [this, MeasureTheory.integral_const_mul]

/-- **Linearity of `loopMellinFourierTransform` Under Addition:** -/
theorem loopMellinFourierTransform_add
    (pw₁ pw₂ : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform (pw₁.add pw₂).f z =
      loopMellinFourierTransform pw₁.f z + loopMellinFourierTransform pw₂.f z := by
  unfold loopMellinFourierTransform PaleyWienerTestFunction.add
  dsimp only
  have : (fun u : ℝ => (pw₁.f u + pw₂.f u) * Complex.exp (Complex.I * z * (u : ℂ))) =
      fun u : ℝ =>
        pw₁.f u * Complex.exp (Complex.I * z * (u : ℂ)) +
          pw₂.f u * Complex.exp (Complex.I * z * (u : ℂ)) := by
    ext u; ring
  rw [this, MeasureTheory.integral_add
    (pw₁.integrable_fourierIntegrand z) (pw₂.integrable_fourierIntegrand z)]

/-- **Explicit Smooth Bump Test Function (`ofBump r R ∈ C_c^∞([-R, R])`):**
Proves `PaleyWienerTestFunction` is genuinely inhabited by nonzero smooth functions
using Mathlib's `ContDiffBump (0 : ℝ)`. -/
noncomputable def PaleyWienerTestFunction.ofBump
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) : PaleyWienerTestFunction where
  f := fun u => (((⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)) u) : ℂ)
  A := R
  hA := lt_trans hr hrR
  smooth := Complex.ofRealCLM.contDiff.comp (⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)).contDiff
  support_subset := by
    intro u hu
    have hzero : (⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)) u = 0 :=
      (⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)).zero_of_le_dist (by
        simp [hu.le])
    simp [hzero]

/-- **Non-Triviality of `ofBump` (`ofBump r R hr hrR` Equals `1` at `0`):** -/
theorem PaleyWienerTestFunction.ofBump_zero
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    (PaleyWienerTestFunction.ofBump r R hr hrR).f 0 = 1 := by
  unfold PaleyWienerTestFunction.ofBump
  dsimp only
  have hone : (⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)) 0 = 1 :=
    (⟨r, R, hr, hrR⟩ : ContDiffBump (0 : ℝ)).one_of_mem_closedBall (by
      simp [Metric.mem_closedBall, hr.le])
  simp [hone]

/-- **`ofBump` Is Not Identically Zero (`PaleyWienerTestFunction` Is Non-Degenerate):** -/
theorem PaleyWienerTestFunction.ofBump_ne_zero
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    (PaleyWienerTestFunction.ofBump r R hr hrR).f ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero 0
  rw [PaleyWienerTestFunction.ofBump_zero] at h0
  exact one_ne_zero h0

/-- **Parseval Value of Self-Convolution at the Origin (`(f * f̃)(0) = ∫ ‖f(v)‖² dv`):** -/
theorem weilSelfConvolution_at_zero (f : ℝ → ℂ) :
    weilSelfConvolution f 0 =
      ∫ v : ℝ, ((Complex.normSq (f v) : ℝ) : ℂ) := by
  unfold weilSelfConvolution weilConvolution weilInvolution
  congr 1
  ext v
  simp [Complex.mul_conj]

/-- **Strict Positivity of the Bump Fourier–Mellin Transform at `z = 0`:** -/
theorem PaleyWienerTestFunction.transform_ofBump_zero_pos
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    0 < (loopMellinFourierTransform (PaleyWienerTestFunction.ofBump r R hr hrR).f 0).re ∧
      (loopMellinFourierTransform (PaleyWienerTestFunction.ofBump r R hr hrR).f 0).im = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  have hval :
      loopMellinFourierTransform (PaleyWienerTestFunction.ofBump r R hr hrR).f 0 =
      ((∫ u : ℝ, b u : ℝ) : ℂ) := by
    unfold loopMellinFourierTransform PaleyWienerTestFunction.ofBump
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact Complex.ofRealCLM.integral_comp_comm (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
  rw [hval]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  have hint : Integrable (fun u : ℝ => b u) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hlow : (2 * r : ℝ) ≤ ∫ u in Icc (-r) r, b u := by
    have hconst : ∫ _u in Icc (-r) r, (1 : ℝ) = 2 * r := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn
      measurableSet_Icc ?_
    intro u hu
    have hone : b u = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.mpr hu)
    linarith
  have hle : ∫ u in Icc (-r) r, b u ≤ ∫ u : ℝ, b u :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun u => b.nonneg)
  linarith

/-- **Strict Positivity of the Modulated Bump Self-Convolution Peak at `t = -freq`:**
Demonstrates that for any spectral frequency `freq : ℝ`, there exists a smooth compactly
supported test function `pw ∈ C_c^∞([-R, R])` whose self-convolution transform is
strictly positive at `t = -freq` and nonnegative everywhere on the real spectral axis. -/
theorem exists_paleyWiener_peak_at
    (freq r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ pw : PaleyWienerTestFunction,
      pw.A = R ∧
      (0 < (loopMellinFourierTransform (weilSelfConvolution pw.f) ((-freq : ℝ) : ℂ)).re) ∧
      (∀ t : ℝ,
        (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
          0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re) := by
  let pw0 := PaleyWienerTestFunction.ofBump r R hr hrR
  let pw := pw0.modulate freq
  refine ⟨pw, rfl, ?_, pw.selfConvolution_nonneg_on_critical_line_unconditional⟩
  rw [pw.selfConvolution_transform_real_eq_normSq (-freq), Complex.ofReal_re]
  have hmod :
      loopMellinFourierTransform pw.f ((-freq : ℝ) : ℂ) =
      loopMellinFourierTransform pw0.f 0 := by
    rw [loopMellinFourierTransform_modulate pw0 freq ((-freq : ℝ) : ℂ)]
    simp
  rw [hmod]
  have hpos := (PaleyWienerTestFunction.transform_ofBump_zero_pos r R hr hrR).1
  have hne : loopMellinFourierTransform pw0.f 0 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hpos
    linarith
  exact Complex.normSq_pos.mpr hne

end GeometricSingularityLoop
