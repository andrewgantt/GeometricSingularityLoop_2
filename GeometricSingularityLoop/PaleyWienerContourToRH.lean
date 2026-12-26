module

public import GeometricSingularityLoop.RiemannZetaSchwarzReflection
public import GeometricSingularityLoop.UnifiedSingularityLoopRH

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Paley–Wiener Weil Positivity Hypothesis (`W(f * f̃) ≥ 0` on `C_c^∞`):**
The converse counterpart to `weilPositivity_paleyWiener_of_RH` (Module 110). -/
def PaleyWienerWeilPositivity : Prop :=
  ∀ pw : PaleyWienerTestFunction,
    0 ≤ (explicitWeilFunctional pw.selfConvolveUnconditional).re

/-- **Two-Shift Antisymmetric Paley–Wiener Interferometer (`g_{a, t₀}(u) = f(u - a) - e^{2 i t₀ a} f(u + a)`):**
Constructed strictly inside `PaleyWienerTestFunction` via `shift`, `smul`, and `add`. -/
noncomputable def PaleyWienerTestFunction.antiShiftPair
    (pw : PaleyWienerTestFunction) (a t₀ : ℝ) : PaleyWienerTestFunction :=
  (pw.shift a).add
    ((pw.shift (-a)).smul (-Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ))))

/-- **Closed-Form Fourier–Mellin Transform of `antiShiftPair`:** -/
theorem loopMellinFourierTransform_antiShiftPair
    (pw : PaleyWienerTestFunction) (a t₀ : ℝ) (z : ℂ) :
    loopMellinFourierTransform (pw.antiShiftPair a t₀).f z =
      (Complex.exp (Complex.I * z * (a : ℂ)) -
        Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
          Complex.exp (-Complex.I * z * (a : ℂ))) *
        loopMellinFourierTransform pw.f z := by
  unfold PaleyWienerTestFunction.antiShiftPair
  rw [loopMellinFourierTransform_add, loopMellinFourierTransform_smul,
      loopMellinFourierTransform_shift, loopMellinFourierTransform_shift]
  have hneg : Complex.I * z * ((-a : ℝ) : ℂ) = -Complex.I * z * (a : ℂ) := by
    push_cast; ring
  rw [hneg]
  ring

/-- **Interferometer Factor `K(a, t₀, z) = 2 - e^{2 i (z - t₀) a} - e^{-2 i (z - t₀) a}`:** -/
noncomputable def antiShiftFactor (a t₀ : ℝ) (z : ℂ) : ℂ :=
  2 - Complex.exp (2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ)) -
    Complex.exp (-2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ))

/-- **Exact Self-Convolution Transform Factorization for `antiShiftPair`:**
For every `z : ℂ`:
`(g_{a,t₀} * g̃_{a,t₀})^(z) = antiShiftFactor a t₀ z * (f * f̃)^(z)`. -/
theorem loopMellinFourierTransform_antiShiftPair_selfConvolution
    (pw : PaleyWienerTestFunction) (a t₀ : ℝ) (z : ℂ) :
    loopMellinFourierTransform (weilSelfConvolution (pw.antiShiftPair a t₀).f) z =
      antiShiftFactor a t₀ z *
        loopMellinFourierTransform (weilSelfConvolution pw.f) z := by
  rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul (pw.antiShiftPair a t₀) z,
      loopMellinFourierTransform_weilSelfConvolution_eq_mul pw z,
      (pw.antiShiftPair a t₀).transform_involution_conj z,
      pw.transform_involution_conj z,
      loopMellinFourierTransform_antiShiftPair pw a t₀ z,
      loopMellinFourierTransform_antiShiftPair pw a t₀ (starRingEnd ℂ z),
      map_mul, map_sub, map_mul]
  have hconj1 :
      starRingEnd ℂ (Complex.exp (Complex.I * starRingEnd ℂ z * (a : ℂ))) =
        Complex.exp (-Complex.I * z * (a : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hconj2 :
      starRingEnd ℂ (Complex.exp (-Complex.I * starRingEnd ℂ z * (a : ℂ))) =
        Complex.exp (Complex.I * z * (a : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hconj3 :
      starRingEnd ℂ (Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ))) =
        Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  rw [hconj1, hconj2, hconj3]
  have he1 :
      Complex.exp (Complex.I * z * (a : ℂ)) * Complex.exp (-Complex.I * z * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 :
      Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
        Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he3 :
      Complex.exp (Complex.I * z * (a : ℂ)) *
        (Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
          Complex.exp (Complex.I * z * (a : ℂ))) =
      Complex.exp (2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have he4 :
      Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
        Complex.exp (-Complex.I * z * (a : ℂ)) *
        Complex.exp (-Complex.I * z * (a : ℂ)) =
      Complex.exp (-2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  unfold antiShiftFactor
  calc
    (Complex.exp (Complex.I * z * (a : ℂ)) -
        Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
          Complex.exp (-Complex.I * z * (a : ℂ))) *
      loopMellinFourierTransform pw.f z *
      ((Complex.exp (-Complex.I * z * (a : ℂ)) -
          Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
            Complex.exp (Complex.I * z * (a : ℂ))) *
        starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)))
      = ((Complex.exp (Complex.I * z * (a : ℂ)) * Complex.exp (-Complex.I * z * (a : ℂ)) +
          (Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
            Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ))) *
          (Complex.exp (Complex.I * z * (a : ℂ)) * Complex.exp (-Complex.I * z * (a : ℂ)))) -
          Complex.exp (Complex.I * z * (a : ℂ)) *
            (Complex.exp (-2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * z * (a : ℂ))) -
          Complex.exp (2 * Complex.I * (t₀ : ℂ) * (a : ℂ)) *
            Complex.exp (-Complex.I * z * (a : ℂ)) *
            Complex.exp (-Complex.I * z * (a : ℂ))) *
        (loopMellinFourierTransform pw.f z *
          starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z))) := by ring
    _ = (2 - Complex.exp (2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ)) -
          Complex.exp (-2 * Complex.I * (z - (t₀ : ℂ)) * (a : ℂ))) *
        (loopMellinFourierTransform pw.f z *
          starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z))) := by
      rw [he1, he2, he3, he4]
      ring

/-- **Real-Axis Evaluation of `antiShiftFactor` (`2 - 2 cos(2 (t - t₀) a) ∈ [0, 4]`):** -/
theorem antiShiftFactor_on_real (a t₀ t : ℝ) :
    antiShiftFactor a t₀ (t : ℂ) =
      ((2 - 2 * Real.cos (2 * (t - t₀) * a) : ℝ) : ℂ) := by
  unfold antiShiftFactor
  have h1 :
      2 * Complex.I * ((t : ℂ) - (t₀ : ℂ)) * (a : ℂ) =
        ((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 :
      -2 * Complex.I * ((t : ℂ) - (t₀ : ℂ)) * (a : ℂ) =
        -(((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, h2]
  have hcos :
      Complex.exp (((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.cos ((2 * (t - t₀) * a : ℝ) : ℂ) := by
    rw [Complex.cos, neg_mul]
    ring
  rw [show 2 - Complex.exp (((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I)) =
      2 - (Complex.exp (((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((2 * (t - t₀) * a : ℝ) : ℂ) * Complex.I))) by ring,
      hcos, ← Complex.ofReal_cos]
  push_cast
  ring

/-- **Uniform Real-Axis Upper Bound (`0 ≤ (g * g̃)^(t) ≤ 4 * (f * f̃)^(t)` for all `a, t : ℝ`):** -/
theorem antiShiftPair_selfConvolution_on_real_le
    (pw : PaleyWienerTestFunction) (a t₀ t : ℝ) :
    (loopMellinFourierTransform (weilSelfConvolution (pw.antiShiftPair a t₀).f) (t : ℂ)).re ≤
      4 * (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re := by
  rw [loopMellinFourierTransform_antiShiftPair_selfConvolution, antiShiftFactor_on_real,
      pw.selfConvolution_transform_real_eq_normSq t]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have hcos : -1 ≤ Real.cos (2 * (t - t₀) * a) := Real.neg_one_le_cos _
  have hfac : 2 - 2 * Real.cos (2 * (t - t₀) * a) ≤ 4 := by linarith
  exact mul_le_mul_of_nonneg_right hfac (Complex.normSq_nonneg _)

/-- **Exact Off-Line Evaluation of `antiShiftFactor` (`-(e^{β a} - e^{-β a})² < 0`):** -/
theorem antiShiftFactor_offline (a t₀ β : ℝ) :
    antiShiftFactor a t₀ ((t₀ : ℂ) + (β : ℂ) * Complex.I) =
      ((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) := by
  unfold antiShiftFactor
  have h1 :
      2 * Complex.I * (((t₀ : ℂ) + (β : ℂ) * Complex.I) - (t₀ : ℂ)) * (a : ℂ) =
        ((-(2 * (β * a)) : ℝ) : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    calc 2 * Complex.I * ((t₀ : ℂ) + (β : ℂ) * Complex.I - (t₀ : ℂ)) * (a : ℂ)
        = 2 * (Complex.I * Complex.I) * ((β : ℂ) * (a : ℂ)) := by ring
      _ = -(2 * ((β : ℂ) * (a : ℂ))) := by rw [hI2]; ring
  have h2 :
      -2 * Complex.I * (((t₀ : ℂ) + (β : ℂ) * Complex.I) - (t₀ : ℂ)) * (a : ℂ) =
        ((2 * (β * a) : ℝ) : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    calc -2 * Complex.I * ((t₀ : ℂ) + (β : ℂ) * Complex.I - (t₀ : ℂ)) * (a : ℂ)
        = -2 * (Complex.I * Complex.I) * ((β : ℂ) * (a : ℂ)) := by ring
      _ = 2 * ((β : ℂ) * (a : ℂ)) := by rw [hI2]; ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  have hreal :
      (2 : ℝ) - Real.exp (-(2 * (β * a))) - Real.exp (2 * (β * a)) =
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 := by
    have he1 : Real.exp (2 * (β * a)) = Real.exp (β * a) * Real.exp (β * a) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-(2 * (β * a))) = Real.exp (-(β * a)) * Real.exp (-(β * a)) := by
      rw [← Real.exp_add]; ring_nf
    have he3 : Real.exp (β * a) * Real.exp (-(β * a)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [he1, he2]
    nlinarith [he3]
  have hcast :
      ((2 : ℂ) - (Real.exp (-(2 * (β * a))) : ℂ) - (Real.exp (2 * (β * a)) : ℂ)) =
        (((2 : ℝ) - Real.exp (-(2 * (β * a))) - Real.exp (2 * (β * a)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, hreal]

/-- **Strict Positivity of the Smooth Bump Transform Along the Imaginary Axis (`b̂(i β) > 0`):** -/
theorem PaleyWienerTestFunction.transform_ofBump_imag_pos
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (β : ℝ) :
    0 < (loopMellinFourierTransform
          (PaleyWienerTestFunction.ofBump r R hr hrR).f ((β : ℂ) * Complex.I)).re ∧
      (loopMellinFourierTransform
          (PaleyWienerTestFunction.ofBump r R hr hrR).f ((β : ℂ) * Complex.I)).im = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  let g : ℝ → ℝ := fun u => b u * Real.exp (-β * u)
  have hg_cont : Continuous g :=
    b.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg_cs : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hval :
      loopMellinFourierTransform
          (PaleyWienerTestFunction.ofBump r R hr hrR).f ((β : ℂ) * Complex.I) =
      ((∫ u : ℝ, g u : ℝ) : ℂ) := by
    unfold loopMellinFourierTransform PaleyWienerTestFunction.ofBump
    have hfun :
        (fun u : ℝ =>
          ((b u : ℝ) : ℂ) * Complex.exp (Complex.I * ((β : ℂ) * Complex.I) * (u : ℂ))) =
        fun u : ℝ => ((g u : ℝ) : ℂ) := by
      ext u
      have harg : Complex.I * ((β : ℂ) * Complex.I) * (u : ℂ) = ((-β * u : ℝ) : ℂ) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        calc Complex.I * ((β : ℂ) * Complex.I) * (u : ℂ)
            = (Complex.I * Complex.I) * ((β : ℂ) * (u : ℂ)) := by ring
          _ = -(β : ℂ) * (u : ℂ) := by rw [hI2]; ring
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm hg_int
  rw [hval]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  have hlow_pos : 0 < 2 * r * Real.exp (-|β| * r) := by positivity
  have hlow : 2 * r * Real.exp (-|β| * r) ≤ ∫ u in Icc (-r) r, g u := by
    have hconst : ∫ _u in Icc (-r) r, Real.exp (-|β| * r) = 2 * r * Real.exp (-|β| * r) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hg_int.integrableOn
      measurableSet_Icc ?_
    intro u hu
    have hone : b u = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.mpr hu)
    dsimp only [g]
    rw [hone, one_mul]
    apply Real.exp_le_exp.mpr
    have habs : |u| ≤ r := abs_le.mpr hu
    have hprod : -(|β| * |u|) ≤ -β * u := by
      have := neg_abs_le (-β * u)
      rwa [abs_mul, abs_neg] at this
    have hmono : |β| * |u| ≤ |β| * r :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg β)
    linarith
  have hle : ∫ u in Icc (-r) r, g u ≤ ∫ u : ℝ, g u :=
    MeasureTheory.setIntegral_le_integral hg_int
      (Filter.Eventually.of_forall fun u => mul_nonneg b.nonneg (Real.exp_pos _).le)
  linarith

/-- **Strict Positivity of the Modulated Bump Self-Convolution at Any Off-Line Point `t₀ + i β`:** -/
theorem modulatedBump_selfConvolution_offline_pos
    (t₀ β r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    0 < (loopMellinFourierTransform
          (weilSelfConvolution ((PaleyWienerTestFunction.ofBump r R hr hrR).modulate (-t₀)).f)
          ((t₀ : ℂ) + (β : ℂ) * Complex.I)).re ∧
      (loopMellinFourierTransform
          (weilSelfConvolution ((PaleyWienerTestFunction.ofBump r R hr hrR).modulate (-t₀)).f)
          ((t₀ : ℂ) + (β : ℂ) * Complex.I)).im = 0 := by
  let bpw := PaleyWienerTestFunction.ofBump r R hr hrR
  let pw0 := bpw.modulate (-t₀)
  have hpos1 := PaleyWienerTestFunction.transform_ofBump_imag_pos r R hr hrR β
  have hpos2 := PaleyWienerTestFunction.transform_ofBump_imag_pos r R hr hrR (-β)
  have h1 :
      loopMellinFourierTransform pw0.f ((t₀ : ℂ) + (β : ℂ) * Complex.I) =
      loopMellinFourierTransform bpw.f ((β : ℂ) * Complex.I) := by
    rw [loopMellinFourierTransform_modulate]
    congr 1; push_cast; ring
  have h2 :
      loopMellinFourierTransform pw0.f (starRingEnd ℂ ((t₀ : ℂ) + (β : ℂ) * Complex.I)) =
      loopMellinFourierTransform bpw.f (((-β : ℝ) : ℂ) * Complex.I) := by
    rw [loopMellinFourierTransform_modulate]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul pw0,
      pw0.transform_involution_conj, h1, h2]
  have hz1 :
      loopMellinFourierTransform bpw.f ((β : ℂ) * Complex.I) =
      (((loopMellinFourierTransform bpw.f ((β : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos1.2
  have hz2 :
      loopMellinFourierTransform bpw.f (((-β : ℝ) : ℂ) * Complex.I) =
      (((loopMellinFourierTransform bpw.f (((-β : ℝ) : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos2.2
  rw [hz1, hz2, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos hpos1.1 hpos2.1, rfl⟩

/-- **Spectral Coordinates of Any Complex Zero (`criticalStripToSpectral ρ = ρ.im + (1/2 - ρ.re) * I`):** -/
theorem criticalStripToSpectral_eq_re_im (ρ : ℂ) :
    criticalStripToSpectral ρ = (ρ.im : ℂ) + ((1 / 2 - ρ.re : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [criticalStripToSpectral_re]
  · simp [criticalStripToSpectral_im]

/-- **Unbounded Growth of `(e^{β a} - e^{-β a})²` as `a → +∞` for Any `β ≠ 0`:** -/
theorem exists_shift_sinh_sq_gt {β : ℝ} (hβ : β ≠ 0) (B : ℝ) :
    ∃ a : ℝ, 0 < a ∧ B < (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 := by
  have habs : 0 < |β| := abs_pos.mpr hβ
  let M : ℝ := max 1 (|B| + 2)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℝ := (Real.log (M + 1) + 1) / |β|
  have ha_pos : 0 < a := by
    have hlog_nonneg : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
    exact div_pos (by linarith) habs
  have hba : |β| * a = Real.log (M + 1) + 1 := mul_div_cancel₀ _ habs.ne'
  have hexp_big : M + 1 < Real.exp (|β| * a) := by
    rw [hba, Real.exp_add, Real.exp_log (by linarith)]
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    nlinarith
  have hexp_small : Real.exp (-(|β| * a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_pos habs ha_pos])
  have hdiff : M < Real.exp (|β| * a) - Real.exp (-(|β| * a)) := by linarith
  have hsq_abs :
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 =
        (Real.exp (|β| * a) - Real.exp (-(|β| * a))) ^ 2 := by
    rcases le_or_gt 0 β with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt]
      have h1 : (-β) * a = -(β * a) := by ring
      rw [h1, neg_neg]
      ring
  refine ⟨a, ha_pos, ?_⟩
  rw [hsq_abs]
  have hBM : B < M := by
    have h1 : |B| + 2 ≤ M := le_max_right _ _
    linarith [le_abs_self B]
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith [le_max_left (1 : ℝ) (|B| + 2)]
  nlinarith

/-- **Canonical Off-Line Interferometer Family Attached to Any Candidate Zero `ρ`:** -/
noncomputable def canonicalOffLineInterferometer (ρ : ℂ) (a : ℝ) : PaleyWienerTestFunction :=
  ((PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate
    (-ρ.im)).antiShiftPair a ρ.im

/-- **Arbitrarily Negative Peak at Any Off-Line Zero Pair `{ρ, 1 - conj ρ}`:**
For every `ρ : ℂ` with `ρ.re ≠ 1/2` and every threshold `M : ℝ`, there exists
`g : PaleyWienerTestFunction` whose self-convolution transform is:
1. Purely real and `< -M` at both `criticalStripToSpectral ρ` and
   `criticalStripToSpectral (1 - conj ρ)`;
2. Purely real and `≥ 0` at every critical-line frequency `t : ℝ`. -/
theorem exists_paleyWiener_arbitrarily_negative_at_offline_zero
    {ρ : ℂ} (hoff : ρ.re ≠ 1 / 2) (M : ℝ) :
    ∃ g : PaleyWienerTestFunction,
      (loopMellinFourierTransform (weilSelfConvolution g.f)
          (criticalStripToSpectral ρ)).im = 0 ∧
      (loopMellinFourierTransform (weilSelfConvolution g.f)
          (criticalStripToSpectral ρ)).re < -M ∧
      (loopMellinFourierTransform (weilSelfConvolution g.f)
          (criticalStripToSpectral (1 - starRingEnd ℂ ρ))).im = 0 ∧
      (loopMellinFourierTransform (weilSelfConvolution g.f)
          (criticalStripToSpectral (1 - starRingEnd ℂ ρ))).re < -M ∧
      (∀ t : ℝ,
        (loopMellinFourierTransform (weilSelfConvolution g.f) (t : ℂ)).im = 0 ∧
          0 ≤ (loopMellinFourierTransform (weilSelfConvolution g.f) (t : ℂ)).re) := by
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by
    intro h0
    dsimp only [β] at h0
    apply hoff
    linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  have hpw0_real :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  obtain ⟨a, _, ha⟩ := exists_shift_sinh_sq_gt hβ (|M| / c₀ + 1)
  have hval :
      loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
        (criticalStripToSpectral ρ) =
      (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ : ℝ)) : ℂ) := by
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change ((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = _
    rw [hpw0_real, ← Complex.ofReal_mul]
  have hmul : (|M| / c₀ + 1) * c₀ < (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hsimp : (|M| / c₀ + 1) * c₀ = |M| + c₀ := by field_simp [hc₀.ne']
  rw [hsimp] at hmul
  refine ⟨pw0.antiShiftPair a ρ.im, ?_, ?_, ?_, ?_,
    (pw0.antiShiftPair a ρ.im).selfConvolution_nonneg_on_critical_line_unconditional⟩
  · rw [hval, Complex.ofReal_im]
  · rw [hval, Complex.ofReal_re]
    linarith [le_abs_self M]
  · rw [criticalStripToSpectral_one_sub_conj, selfConvolution_transform_conj,
        hval, Complex.conj_ofReal, Complex.ofReal_im]
  · rw [criticalStripToSpectral_one_sub_conj, selfConvolution_transform_conj,
        hval, Complex.conj_ofReal, Complex.ofReal_re]
    linarith [le_abs_self M]

/-- **Unconditional Exclusion of Any Isolated Off-Line Zero Pair Under `PaleyWienerContourSequence` + Weil Positivity:**
If `ρ` is a critical-strip zero with `ρ.re ≠ 1/2` that is eventually enclosed in
`(seq.zeroSet k).zeros` and all other enclosed zeros outside `{ρ, 1 - conj ρ}` lie on
the critical line `Re(s) = 1/2`, then `canonicalOffLineInterferometer ρ a` drives
`(explicitWeilFunctional (g * g̃)).re < 0`, contradicting `PaleyWienerWeilPositivity`. -/
theorem no_isolated_offline_zero_of_paleyWiener_weilPositivity
    (seq : PaleyWienerContourSequence)
    (hWeilPos : PaleyWienerWeilPositivity)
    {ρ : ℂ} (hoff : ρ.re ≠ 1 / 2)
    (hev : ∀ᶠ k : ℕ in atTop, ρ ∈ (seq.zeroSet k).zeros)
    (hothers : ∀ᶠ k : ℕ in atTop,
      ∀ ρ' ∈ (seq.zeroSet k).zeros,
        ρ' ≠ ρ → ρ' ≠ 1 - starRingEnd ℂ ρ → ρ'.re = 1 / 2) :
    False := by
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by intro h0; dsimp only [β] at h0; apply hoff; linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  let W0 : ℝ := (explicitWeilFunctional pw0.selfConvolveUnconditional).re
  obtain ⟨a, _, ha⟩ := exists_shift_sinh_sq_gt hβ ((4 * |W0| + 1) / c₀ + 1)
  let g : PaleyWienerTestFunction := pw0.antiShiftPair a ρ.im
  have hpw0_r :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  have hpw0_at_rho :
      loopMellinFourierTransform (weilSelfConvolution pw0.f) (criticalStripToSpectral ρ) =
        (c₀ : ℂ) := by
    rw [criticalStripToSpectral_eq_re_im]
    exact hpw0_r
  have hpw0_at_conj :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        (criticalStripToSpectral (1 - starRingEnd ℂ ρ)) = (c₀ : ℂ) := by
    rw [criticalStripToSpectral_one_sub_conj, selfConvolution_transform_conj, hpw0_at_rho,
        Complex.conj_ofReal]
  have hg_at_rho :
      (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ)).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    change (loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
      (criticalStripToSpectral ρ)).re = _
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re = _
    rw [hpw0_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hg_at_conj :
      (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral (1 - starRingEnd ℂ ρ))).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    rw [criticalStripToSpectral_one_sub_conj, selfConvolution_transform_conj,
        Complex.conj_re, hg_at_rho]
  have hlim_g := (seq.tendsto_selfConvolution_re_explicit_formula g).1
  have hlim_0 := (seq.tendsto_selfConvolution_re_explicit_formula pw0).1
  have hlim_rhs :
      Tendsto
        (fun k : ℕ =>
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ +
            4 * (finiteZeroSpectralSum (weilSelfConvolution pw0.f) (seq.zeroSet k).zeros).re)
        atTop
        (𝓝 (-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + 4 * W0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_0)
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSum (weilSelfConvolution g.f) (seq.zeroSet k).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ +
            4 * (finiteZeroSpectralSum (weilSelfConvolution pw0.f) (seq.zeroSet k).zeros).re := by
    filter_upwards [hev, hothers] with k hk_mem hk_others
    unfold finiteZeroSpectralSum
    rw [Complex.re_sum, Complex.re_sum]
    have hsplit_g := Finset.add_sum_erase (seq.zeroSet k).zeros
      (fun ρ' => (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ')).re) hk_mem
    have hsplit_0 := Finset.add_sum_erase (seq.zeroSet k).zeros
      (fun ρ' => (loopMellinFourierTransform (weilSelfConvolution pw0.f)
        (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit_g, ← hsplit_0, hg_at_rho, hpw0_at_rho, Complex.ofReal_re]
    have hsum_le :
        ∑ ρ' ∈ (seq.zeroSet k).zeros.erase ρ,
          (loopMellinFourierTransform (weilSelfConvolution g.f)
            (criticalStripToSpectral ρ')).re ≤
        ∑ ρ' ∈ (seq.zeroSet k).zeros.erase ρ,
          4 * (loopMellinFourierTransform (weilSelfConvolution pw0.f)
            (criticalStripToSpectral ρ')).re := by
      refine Finset.sum_le_sum fun ρ' hρ' => ?_
      have hne_rho : ρ' ≠ ρ := (Finset.mem_erase.mp hρ').1
      have hmem_k : ρ' ∈ (seq.zeroSet k).zeros := (Finset.mem_erase.mp hρ').2
      by_cases hconj : ρ' = 1 - starRingEnd ℂ ρ
      · subst hconj
        rw [hg_at_conj, hpw0_at_conj, Complex.ofReal_re]
        have hsq_nonneg : 0 ≤ (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 := sq_nonneg _
        nlinarith
      · have hre_half : ρ'.re = 1 / 2 := hk_others ρ' hmem_k hne_rho hconj
        have hspec : criticalStripToSpectral ρ' = (ρ'.im : ℂ) := by
          apply Complex.ext
          · exact criticalStripToSpectral_re ρ'
          · exact (re_eq_half_iff_spectral_im_eq_zero ρ').mp hre_half
        rw [hspec]
        exact antiShiftPair_selfConvolution_on_real_le pw0 a ρ.im ρ'.im
    rw [← Finset.mul_sum] at hsum_le
    linarith
  have hW_le :
      (explicitWeilFunctional g.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + 4 * W0 :=
    le_of_tendsto_of_tendsto hlim_g hlim_rhs hineq_ev
  have hmul : ((4 * |W0| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hsimp : ((4 * |W0| + 1) / c₀ + 1) * c₀ = 4 * |W0| + 1 + c₀ := by
    field_simp [hc₀.ne']
  rw [hsimp] at hmul
  have hneg : (explicitWeilFunctional g.selfConvolveUnconditional).re < 0 := by
    linarith [le_abs_self W0]
  linarith [hWeilPos g]

/-- **Off-Line Zero Residual Domination Hypothesis Along `PaleyWienerContourSequence`:**
Captures the exact remaining analytic isolation condition needed for arbitrary
(possibly multiple) off-line zeros: every off-line zero `ρ` is eventually enclosed
and the complementary spectral sum over `(seq.zeroSet k).zeros.erase ρ` for
`canonicalOffLineInterferometer ρ a` is uniformly bounded above in `a > 0`. -/
structure PaleyWienerOffLineDomination (seq : PaleyWienerContourSequence) : Prop where
  eventually_enclosed :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∀ᶠ k : ℕ in atTop, ρ ∈ (seq.zeroSet k).zeros
  residual_upper_bound :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
      ∃ C : ℝ, ∀ a : ℝ, 0 < a →
        ∀ᶠ k : ℕ in atTop,
          ∑ ρ' ∈ (seq.zeroSet k).zeros.erase ρ,
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **Top-Level Paley–Wiener Contour Closure Theorem (`_root_.RiemannHypothesis`):**
Combines `PaleyWienerContourSequence`, `PaleyWienerWeilPositivity`, and
`PaleyWienerOffLineDomination` to prove Mathlib's canonical `_root_.RiemannHypothesis`
by exhibiting an explicit self-convolved Paley–Wiener interferometer whose
Weil functional value is strictly negative for any off-line critical-strip zero. -/
theorem riemannHypothesis_of_paleyWienerContourSequence
    (seq : PaleyWienerContourSequence)
    (hWeilPos : PaleyWienerWeilPositivity)
    (hDom : PaleyWienerOffLineDomination seq) :
    _root_.RiemannHypothesis := by
  refine gsl_canonical_riemann_hypothesis ⟨?_⟩
  intro ρ h0 h1 hz
  by_contra hoff
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by intro h0'; dsimp only [β] at h0'; apply hoff; linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  have hpw0_r :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  obtain ⟨C, hC⟩ := hDom.residual_upper_bound ρ h0 h1 hz hoff
  obtain ⟨a, ha_pos, ha⟩ := exists_shift_sinh_sq_gt hβ ((|C| + 1) / c₀ + 1)
  let g : PaleyWienerTestFunction := canonicalOffLineInterferometer ρ a
  have hg_at_rho :
      (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ)).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    change (loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
      (criticalStripToSpectral ρ)).re = _
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re = _
    rw [hpw0_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlim_g := (seq.tendsto_selfConvolution_re_explicit_formula g).1
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSum (weilSelfConvolution g.f) (seq.zeroSet k).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C := by
    filter_upwards [hDom.eventually_enclosed ρ h0 h1 hz hoff, hC a ha_pos] with k hk_mem hk_res
    unfold finiteZeroSpectralSum
    rw [Complex.re_sum]
    have hsplit := Finset.add_sum_erase (seq.zeroSet k).zeros
      (fun ρ' => (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit, hg_at_rho]
    linarith
  have hW_le :
      (explicitWeilFunctional g.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C :=
    le_of_tendsto hlim_g hineq_ev
  have hmul : ((|C| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hsimp : ((|C| + 1) / c₀ + 1) * c₀ = |C| + 1 + c₀ := by
    field_simp [hc₀.ne']
  rw [hsimp] at hmul
  have hneg : (explicitWeilFunctional g.selfConvolveUnconditional).re < 0 := by
    linarith [le_abs_self C]
  linarith [hWeilPos g]

end GeometricSingularityLoop
