module

public import GeometricSingularityLoop.VerticalContourArchimedeanReduction

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- **Complex Digamma Function (`ψ(s) = Γ'(s) / Γ(s)`):** -/
noncomputable def digamma (s : ℂ) : ℂ :=
  _root_.deriv Complex.Gamma s / Complex.Gamma s

/-- **Differentiability of `Complex.Gamma` Away from Non-Positive Integers (`Gamma s ≠ 0`):** -/
theorem differentiableAt_Gamma_of_ne_zero {s : ℂ} (hG : Complex.Gamma s ≠ 0) :
    DifferentiableAt ℂ Complex.Gamma s := by
  refine Complex.differentiableAt_Gamma s ?_
  intro m hm
  apply hG
  rw [hm]
  exact Complex.Gamma_neg_nat_eq_zero m

/-- **Unconditional Exact Closed Form of `gammaRLogDeriv`:**
`Γℝ'(s) / Γℝ(s) = -(log π / 2) + (1 / 2) * ψ(s / 2)` for every `s` with `Γℝ(s) ≠ 0`. -/
theorem gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma
    {s : ℂ} (hG : Complex.Gammaℝ s ≠ 0) :
    gammaRLogDeriv s =
      -((Real.log Real.pi / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * digamma (s / 2) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hG_half : Complex.Gamma (s / 2) ≠ 0 := by
    intro h0
    apply hG
    rw [Complex.Gammaℝ_def, h0, mul_zero]
  have hpow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi_ne]
    exact Complex.exp_ne_zero _
  have hlog_pi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hd_lin1 : HasDerivAt (fun w : ℂ => -w / 2) (-(1 / 2 : ℂ)) s := by
    have h := (hasDerivAt_id s).neg.div_const (2 : ℂ)
    rw [← neg_div]
    exact h
  have hd_pow :
      HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2 : ℂ))) s :=
    hd_lin1.const_cpow (Or.inl hpi_ne)
  have hd_lin2 : HasDerivAt (fun w : ℂ => w / 2) (1 / 2 : ℂ) s :=
    (hasDerivAt_id s).div_const (2 : ℂ)
  have hd_gam :
      HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
        (_root_.deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ)) s :=
    (differentiableAt_Gamma_of_ne_zero hG_half).hasDerivAt.comp s hd_lin2
  have hd_prod :
      HasDerivAt Complex.Gammaℝ
        (((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2 : ℂ))) *
            Complex.Gamma (s / 2) +
          (Real.pi : ℂ) ^ (-s / 2) * (_root_.deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ))) s := by
    have hfun : Complex.Gammaℝ = fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
      ext w; exact Complex.Gammaℝ_def w
    rw [hfun]
    exact hd_pow.mul hd_gam
  unfold gammaRLogDeriv digamma
  rw [hd_prod.deriv, Complex.Gammaℝ_def, hlog_pi]
  push_cast
  field_simp [hpow_ne, hG_half]

/-- **Digamma Functional Recursion (`ψ(s + 1) = ψ(s) + s⁻¹`):** -/
theorem digamma_add_one {s : ℂ} (hs : s ≠ 0) (hG : Complex.Gamma s ≠ 0) :
    digamma (s + 1) = digamma s + s⁻¹ := by
  have hd_s : HasDerivAt Complex.Gamma (_root_.deriv Complex.Gamma s) s :=
    (differentiableAt_Gamma_of_ne_zero hG).hasDerivAt
  have hd_rhs :
      HasDerivAt (fun w : ℂ => w * Complex.Gamma w)
        (1 * Complex.Gamma s + s * _root_.deriv Complex.Gamma s) s :=
    (hasDerivAt_id s).mul hd_s
  have hG1 : Complex.Gamma (s + 1) ≠ 0 := by
    rw [Complex.Gamma_add_one s hs]
    exact mul_ne_zero hs hG
  have hd_lhs :
      HasDerivAt (fun w : ℂ => Complex.Gamma (w + 1))
        (_root_.deriv Complex.Gamma (s + 1)) s := by
    have h1 := (differentiableAt_Gamma_of_ne_zero hG1).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const (1 : ℂ))
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hev : (fun w : ℂ => Complex.Gamma (w + 1)) =ᶠ[𝓝 s] fun w : ℂ => w * Complex.Gamma w := by
    refine Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hs) fun w hw => ?_
    exact Complex.Gamma_add_one w hw
  have hderiv : _root_.deriv Complex.Gamma (s + 1) =
      Complex.Gamma s + s * _root_.deriv Complex.Gamma s := by
    have h := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    simpa only [one_mul] using h
  unfold digamma
  rw [hderiv, Complex.Gamma_add_one s hs]
  field_simp [hs, hG]
  ring

/-- **`Gammaℝ` Logarithmic Derivative Functional Recursion (`Γℝ'/Γℝ(s + 2) = Γℝ'/Γℝ(s) + s⁻¹`):** -/
theorem gammaRLogDeriv_add_two {s : ℂ} (hs : s ≠ 0) (hG : Complex.Gammaℝ s ≠ 0) :
    gammaRLogDeriv (s + 2) = gammaRLogDeriv s + s⁻¹ := by
  have hG_half : Complex.Gamma (s / 2) ≠ 0 := by
    intro h0; apply hG; rw [Complex.Gammaℝ_def, h0, mul_zero]
  have hs_half : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  have hG2 : Complex.Gammaℝ (s + 2) ≠ 0 := by
    rw [Complex.Gammaℝ_def, show (s + 2) / 2 = s / 2 + 1 by ring,
        Complex.Gamma_add_one (s / 2) hs_half]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    refine mul_ne_zero ?_ (mul_ne_zero hs_half hG_half)
    rw [Complex.cpow_def_of_ne_zero hpi_ne]
    exact Complex.exp_ne_zero _
  rw [gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG2,
      gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG,
      show (s + 2) / 2 = s / 2 + 1 by ring,
      digamma_add_one hs_half hG_half]
  field_simp [hs]
  ring

/-- **Unconditional Schwarz Reflection for `gammaRLogDeriv`:** -/
theorem gammaRLogDeriv_conj {s : ℂ} (hG : Complex.Gammaℝ s ≠ 0) :
    gammaRLogDeriv (starRingEnd ℂ s) = starRingEnd ℂ (gammaRLogDeriv s) := by
  have hGc : Complex.Gammaℝ (starRingEnd ℂ s) ≠ 0 := by
    rw [Complex.Gammaℝ_conj]; exact (map_ne_zero _).mpr hG
  have hd : HasDerivAt Complex.Gammaℝ (_root_.deriv Complex.Gammaℝ s) s :=
    (differentiableAt_Gammaℝ_of_ne_zero hG).hasDerivAt
  have hd_conj :
      HasDerivAt (fun w : ℂ => starRingEnd ℂ (Complex.Gammaℝ (starRingEnd ℂ w)))
        (starRingEnd ℂ (_root_.deriv Complex.Gammaℝ s)) (starRingEnd ℂ s) :=
    hasDerivAt_conj_comp_conj (f := Complex.Gammaℝ) (z := starRingEnd ℂ s)
      (by rw [Complex.conj_conj]; exact hd)
  have hfun : (fun w : ℂ => starRingEnd ℂ (Complex.Gammaℝ (starRingEnd ℂ w))) = Complex.Gammaℝ := by
    ext w
    rw [Complex.Gammaℝ_conj, Complex.conj_conj]
  rw [hfun] at hd_conj
  unfold gammaRLogDeriv
  rw [hd_conj.deriv, Complex.Gammaℝ_conj, map_div₀]

/-- **Symmetric Pair Expansion (`Γℝ'/Γℝ(s) + Γℝ'/Γℝ(1 - s) = -log π + (1/2)(ψ(s/2) + ψ((1-s)/2))`):** -/
theorem gammaRLogDeriv_pair_eq_neg_log_pi_add_half_digamma_pair
    {s : ℂ} (hG : Complex.Gammaℝ s ≠ 0) (hG1 : Complex.Gammaℝ (1 - s) ≠ 0) :
    gammaRLogDeriv s + gammaRLogDeriv (1 - s) =
      -((Real.log Real.pi : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (digamma (s / 2) + digamma ((1 - s) / 2)) := by
  rw [gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG,
      gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG1]
  push_cast
  ring

/-- **Unconditional Extraction of the Leading `-(log π) * f(0)` Term of `explicitArchimedeanTrace`:**
Evaluates the constant `-log π` portion of `verticalArchimedeanGammaIntegral` over `y ∈ ℝ`
via Module 117 Fourier inversion at `u = 0`. -/
theorem vertical_const_log_pi_fullLine_eq
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          (-((Real.log Real.pi : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      -(pw.f 0) * (Real.log Real.pi : ℂ) := by
  have hpi_cancel :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    push_cast
    field_simp [h2pi, Complex.I_ne_zero]
  rw [← mul_assoc, hpi_cancel, MeasureTheory.integral_const_mul]
  have hfun :
      (fun y : ℝ =>
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ =>
        loopMellinFourierTransform (pw.reflect.expTilt σ₀).f (y : ℂ) *
          Complex.exp (-Complex.I * (y : ℂ) * ((0 : ℝ) : ℂ)) := by
    ext y
    rw [loopMellinFourierTransform_rightVertical_eq_expTilt]
    simp
  rw [hfun,
      show ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (-((Real.log Real.pi : ℝ) : ℂ) *
            ∫ y : ℝ, loopMellinFourierTransform (pw.reflect.expTilt σ₀).f (y : ℂ) *
              Complex.exp (-Complex.I * (y : ℂ) * ((0 : ℝ) : ℂ))) =
        -((Real.log Real.pi : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ y : ℝ, loopMellinFourierTransform (pw.reflect.expTilt σ₀).f (y : ℂ) *
              Complex.exp (-Complex.I * (y : ℂ) * ((0 : ℝ) : ℂ))) by ring,
      (pw.reflect.expTilt σ₀).fourier_inversion_unconditional 0]
  unfold PaleyWienerTestFunction.expTilt PaleyWienerTestFunction.reflect
  simp
  ring

/-- **Asymptotic Convergence (`T → +∞`) of the Truncated `-log π` Vertical Integral to `-(f 0) * log π`:** -/
theorem tendsto_vertical_const_log_pi_term
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ) :
    Tendsto
      (fun T : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            (-((Real.log Real.pi : ℝ) : ℂ)) *
            loopMellinFourierTransform pw.reflect.f
              (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
      atTop
      (𝓝 (-(pw.f 0) * (Real.log Real.pi : ℂ))) := by
  have hint :
      Integrable (fun y : ℝ =>
        (-((Real.log Real.pi : ℝ) : ℂ)) *
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) volume := by
    have heq :
        (fun y : ℝ =>
          (-((Real.log Real.pi : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
        fun y : ℝ =>
          (-((Real.log Real.pi : ℝ) : ℂ)) *
          loopMellinFourierTransform (pw.reflect.expTilt σ₀).f (y : ℂ) := by
      ext y; rw [loopMellinFourierTransform_rightVertical_eq_expTilt]
    rw [heq]
    exact (pw.reflect.expTilt σ₀).integrable_transform_real.const_mul _
  rw [← vertical_const_log_pi_fullLine_eq pw σ₀]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  exact (htend.const_mul Complex.I).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹

end GeometricSingularityLoop
