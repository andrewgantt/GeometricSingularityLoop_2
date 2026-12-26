module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import GeometricSingularityLoop.GammaRLogDerivExplicitFormula

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- **Exact Identification of `GeometricSingularityLoop.digamma` with Mathlib's `Complex.digamma`:** -/
theorem digamma_eq_complex_digamma (s : ℂ) :
    digamma s = Complex.digamma s := by
  unfold digamma
  rw [Complex.digamma_def, logDeriv_apply]

/-- **Pure Vertical Digamma Contour Integral (`D_vert(σ₀, T; pw)`):**
The remaining digamma integral after unconditionally extracting both
`-explicitPrimeOrbitTrace pw.f` (Modules 117–120) and `-(pw.f 0) * log π` (Module 121). -/
noncomputable def verticalDigammaPairIntegral
    (σ₀ T : ℝ) (pw : PaleyWienerTestFunction) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I * ∫ y : ℝ in (-T)..T,
      ((1 / 2 : ℂ) *
        (digamma ((((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) +
          digamma ((1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))

/-- **Continuity of the Vertical Digamma Pair Along `Re(s) = 1/2 + σ₀`:** -/
theorem continuous_verticalDigammaPair
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀) :
    Continuous (fun y : ℝ =>
      (1 / 2 : ℂ) *
        (digamma ((((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) +
          digamma ((1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2))) := by
  have heq :
      (fun y : ℝ =>
        (1 / 2 : ℂ) *
          (digamma ((((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) +
            digamma ((1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2))) =
      fun y : ℝ =>
        (gammaRLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
          gammaRLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
          ((Real.log Real.pi : ℝ) : ℂ) := by
    ext y
    have hG1 : Complex.Gammaℝ (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hG2 : Complex.Gammaℝ (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 :=
      gammaR_one_sub_rightVertical_ne_zero hav y
    rw [gammaRLogDeriv_pair_eq_neg_log_pi_add_half_digamma_pair hG1 hG2]
    ring
  rw [heq]
  have hcont_g1 : Continuous (fun y : ℝ =>
      gammaRLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have hd : DifferentiableOn ℂ gammaRLogDeriv {s : ℂ | 0 < s.re} := fun s hs =>
      (differentiableAt_gammaRLogDeriv (Complex.Gammaℝ_ne_zero_of_re_pos hs)).differentiableWithinAt
    exact hd.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => by simp; linarith)
  have hcont_g2 : Continuous (fun y : ℝ =>
      gammaRLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    have hd : DifferentiableOn ℂ gammaRLogDeriv {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0} :=
      fun w hw => (differentiableAt_gammaRLogDeriv (fun h0 => hw (by simp [h0]))).differentiableWithinAt
    exact hd.continuousOn.comp_continuous
      (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      (fun y => inv_ne_zero (gammaR_one_sub_rightVertical_ne_zero hav y))
  exact (hcont_g1.add hcont_g2).add continuous_const

/-- **Exact Split of `verticalArchimedeanGammaIntegral` into `-log π` Term + Pure Digamma Integral:** -/
theorem verticalArchimedeanGammaIntegral_eq_log_pi_add_digamma
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀)
    (T : ℝ) (pw : PaleyWienerTestFunction) :
    verticalArchimedeanGammaIntegral σ₀ T pw =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ in (-T)..T,
          (-((Real.log Real.pi : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      verticalDigammaPairIntegral σ₀ T pw := by
  have hcont_spec : Continuous (fun y : ℝ =>
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
    (differentiable_loopMellinFourierTransform_spectral pw.reflect).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hint_logpi : IntervalIntegrable (fun y : ℝ =>
      (-((Real.log Real.pi : ℝ) : ℂ)) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      volume (-T) T :=
    (continuous_const.mul hcont_spec).intervalIntegrable _ _
  have hint_dig : IntervalIntegrable (fun y : ℝ =>
      ((1 / 2 : ℂ) *
        (digamma ((((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) +
          digamma ((1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      volume (-T) T :=
    ((continuous_verticalDigammaPair hσ₀ hav).mul hcont_spec).intervalIntegrable _ _
  unfold verticalArchimedeanGammaIntegral verticalDigammaPairIntegral
  have hfun :
      (fun y : ℝ =>
        (gammaRLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
          gammaRLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ =>
        (-((Real.log Real.pi : ℝ) : ℂ)) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        ((1 / 2 : ℂ) *
          (digamma ((((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) +
            digamma ((1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2))) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    ext y
    have hG1 : Complex.Gammaℝ (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hG2 : Complex.Gammaℝ (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 :=
      gammaR_one_sub_rightVertical_ne_zero hav y
    rw [gammaRLogDeriv_pair_eq_neg_log_pi_add_half_digamma_pair hG1 hG2]
    ring
  rw [hfun, intervalIntegral.integral_add hint_logpi hint_dig]
  ring

/-- **Asymptotic Reduction of `verticalArchimedeanGammaIntegral` to `verticalDigammaPairIntegral`:** -/
theorem tendsto_verticalArchimedeanGammaIntegral_of_digamma_limit
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀)
    (pw : PaleyWienerTestFunction) {D_lim : ℂ}
    (hDig : Tendsto (fun T : ℝ => verticalDigammaPairIntegral σ₀ T pw) atTop (𝓝 D_lim)) :
    Tendsto (fun T : ℝ => verticalArchimedeanGammaIntegral σ₀ T pw) atTop
      (𝓝 (-(pw.f 0) * (Real.log Real.pi : ℂ) + D_lim)) := by
  have hLogPi := tendsto_vertical_const_log_pi_term pw σ₀
  have hSum := hLogPi.add hDig
  refine hSum.congr fun T => ?_
  exact (verticalArchimedeanGammaIntegral_eq_log_pi_add_digamma hσ₀ hav T pw).symm

/-- **Full Vertical Contour Reduction Directly to the Pure Digamma-Mellin Target:**
Combines Modules 117–122 to prove that once `verticalDigammaPairIntegral σ₀ T pw` converges
to `weilPoleContribution pw.f - ∫ u, (pw.f u - pw.f 0 * exp(-|u|/2)) * archimedeanCoshKernel u`,
the full normalized `guinandWeilVerticalIntegral` converges unconditionally to
`explicitWeilFunctional pw = explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f`. -/
theorem tendsto_normalized_guinandWeilVerticalIntegral_of_digamma_target
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀)
    (pw : PaleyWienerTestFunction)
    (hDig : Tendsto (fun T : ℝ => verticalDigammaPairIntegral σ₀ T pw) atTop
      (𝓝 (weilPoleContribution pw.f -
        ∫ u : ℝ, (pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
          (archimedeanCoshKernel u : ℂ)))) :
    Tendsto
      (fun T : ℝ =>
        if hT : 0 < T then
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral ⟨σ₀, T, hσ₀, hT⟩ (weilZetaContourIntegrand pw)
        else 0)
      atTop
      (𝓝 (explicitWeilFunctional pw)) := by
  have hArch := tendsto_verticalArchimedeanGammaIntegral_of_digamma_limit hσ₀ hav pw hDig
  have hA_eq :
      -(pw.f 0) * (Real.log Real.pi : ℂ) +
        (weilPoleContribution pw.f -
          ∫ u : ℝ, (pw.f u - pw.f 0 * Complex.exp (-((|u| / 2 : ℝ) : ℂ))) *
            (archimedeanCoshKernel u : ℂ)) =
      explicitArchimedeanTrace pw.f := by
    unfold explicitArchimedeanTrace archimedeanDensityIntegral
    ring
  rw [hA_eq] at hArch
  exact tendsto_normalized_guinandWeilVerticalIntegral_of_archimedean_limit hσ₀ hav pw hArch

/-- **Unconditional Reflection + Duplication Identity for the Digamma Pair (Titchmarsh / Iwaniec–Kowalski):**
Using Mathlib's `Complex.digamma_one_sub` and `Complex.digamma_two_mul`, proves
`(1/2) * (ψ(s/2) + ψ((1 - s)/2)) = ψ(s) - log 2 + (π / 2) * cot (π * ((s + 1) / 2))`
for every `s : ℂ` with `s ∉ -ℕ` and `(s + 1) / 2 ∉ ℤ`. -/
theorem half_digamma_pair_eq_digamma_sub_log_two_add_cot
    {s : ℂ} (hs_neg : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hs_odd : ∀ n : ℤ, (s + 1) / 2 ≠ (n : ℂ)) :
    (1 / 2 : ℂ) * (digamma (s / 2) + digamma ((1 - s) / 2)) =
      digamma s - Complex.log 2 +
        ((Real.pi : ℂ) / 2) * Complex.cot ((Real.pi : ℂ) * ((s + 1) / 2)) := by
  simp only [digamma_eq_complex_digamma]
  have hrefl := Complex.digamma_one_sub hs_odd
  have h1 : (1 : ℂ) - (s + 1) / 2 = (1 - s) / 2 := by ring
  rw [h1] at hrefl
  have hdup := Complex.digamma_two_mul (s := s / 2) (by
    intro m; rw [show 2 * (s / 2) = s by ring]; exact hs_neg m)
  rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at hdup
  rw [hrefl]
  linear_combination -hdup

/-- **Specialized Reflection + Duplication Identity Everywhere on the Canonical Line `Re(s) = 3/2` (`σ₀ = 1`):**
Since `Re(s) = 3/2` avoids both `-ℕ` and `2ℤ - 1`, holds for EVERY `y : ℝ`! -/
theorem half_digamma_pair_on_line_three_halves (y : ℝ) :
    let s : ℂ := ((1 / 2 + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    (1 / 2 : ℂ) * (digamma (s / 2) + digamma ((1 - s) / 2)) =
      digamma s - Complex.log 2 +
        ((Real.pi : ℂ) / 2) * Complex.cot ((Real.pi : ℂ) * ((s + 1) / 2)) := by
  dsimp only
  refine half_digamma_pair_eq_digamma_sub_log_two_add_cot ?_ ?_
  · intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    have h4 : (5 : ℝ) = 4 * (n : ℝ) := by linarith
    have h4z : (5 : ℤ) = 4 * n := by exact_mod_cast h4
    omega

end GeometricSingularityLoop
