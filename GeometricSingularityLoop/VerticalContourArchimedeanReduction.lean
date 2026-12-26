module

public import GeometricSingularityLoop.VonMangoldtPrimeOrbitIdentification

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- **Non-Pole Condition on the Left Vertical Line (`Re(s) = 1/2 - σ₀ ∉ -2ℕ`):**
Ensures `Complex.Gammaℝ (1 - s)` never vanishes anywhere along the reflected
vertical line `s = (1/2 + σ₀) + i y`, including at `y = 0`. -/
def avoidsTrivialGammaPoles (σ₀ : ℝ) : Prop :=
  ∀ n : ℕ, (1 / 2 - σ₀ : ℝ) ≠ -(2 * (n : ℝ))

/-- **Canonical Choice `σ₀ = 1` Unconditionally Satisfies `avoidsTrivialGammaPoles`:**
Here `1/2 - σ₀ = -1/2`, which is never an even non-positive integer `-2n`. -/
theorem avoidsTrivialGammaPoles_one : avoidsTrivialGammaPoles 1 := by
  intro n heq
  have h2 : (1 : ℝ) = 4 * (n : ℝ) := by linarith
  have hn_int : (1 : ℤ) = 4 * (n : ℤ) := by exact_mod_cast h2
  omega

/-- **Unconditional Nonvanishing of `Complex.Gammaℝ (1 - ((1/2 + σ₀) + i y))`:** -/
theorem gammaR_one_sub_rightVertical_ne_zero
    {σ₀ : ℝ} (hav : avoidsTrivialGammaPoles σ₀) (y : ℝ) :
    Complex.Gammaℝ (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
  have hre := congrArg Complex.re hn
  simp at hre
  exact hav n (by linarith)

/-- **Unconditional Functional-Equation Identity Everywhere on the Right Vertical Line (`∀ y : ℝ`):**
Strengthens `zetaLogDeriv_one_sub_of_one_lt_re_im_ne_zero` to include `y = 0` whenever
`1/2 < σ₀` and `avoidsTrivialGammaPoles σ₀`. -/
theorem zetaLogDeriv_one_sub_rightVertical
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀) (y : ℝ) :
    -zetaLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      zetaLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
        gammaRLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
        gammaRLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  set s : ℂ := ((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs_re; simp at hs_re
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hG1 : Complex.Gammaℝ (1 - s) ≠ 0 := gammaR_one_sub_rightVertical_ne_zero hav y
  have hz1 : riemannZeta (1 - s) ≠ 0 := by
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    rw [riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub]
    refine div_ne_zero ?_ hG1
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    intro hcomp0
    exact hz (by rw [hcomp0, zero_div])
  have h := zetaLogDeriv_one_sub_add_zetaLogDeriv hs0 hs1 hz hz1 hG hG1
  linear_combination -h

/-- **Holomorphicity of `gammaRLogDeriv` Away from Non-Positive Even Integers:** -/
theorem differentiableAt_gammaRLogDeriv {s : ℂ} (hG : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ gammaRLogDeriv s := by
  have hopen : IsOpen {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0} :=
    isOpen_ne_fun Complex.differentiable_Gammaℝ_inv.continuous continuous_const
  have hd_on : DifferentiableOn ℂ Complex.Gammaℝ {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0} :=
    fun w hw => (differentiableAt_Gammaℝ_of_ne_zero fun h0 => hw (by simp [h0])).differentiableWithinAt
  have hd_deriv : DifferentiableAt ℂ (_root_.deriv Complex.Gammaℝ) s :=
    (hd_on.deriv hopen).differentiableAt (hopen.mem_nhds (inv_ne_zero hG))
  unfold gammaRLogDeriv
  exact hd_deriv.div (differentiableAt_Gammaℝ_of_ne_zero hG) hG

/-- **Vertical Archimedean Gamma Contour Integral (`A_vert(σ₀, T; pw)`):**
The pure `Γℝ'/Γℝ(s) + Γℝ'/Γℝ(1 - s)` vertical contour remainder remaining after
extracting the unconditional two-sided prime-orbit trace `-explicitPrimeOrbitTrace pw.f`. -/
noncomputable def verticalArchimedeanGammaIntegral
    (σ₀ T : ℝ) (pw : PaleyWienerTestFunction) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I * ∫ y : ℝ in (-T)..T,
      (gammaRLogDeriv (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
        gammaRLogDeriv (1 - (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))

/-- **Exact Unconditional Decomposition of `guinandWeilVerticalIntegral`:**
For any `box : GuinandWeilBox` avoiding trivial Gamma poles (`avoidsTrivialGammaPoles box.σ₀`)
and any `pw : PaleyWienerTestFunction`, the normalized vertical contour integral splits
identically into the two-sided right-vertical prime-orbit integrals (for `pw` and `pw.reflect`)
plus `verticalArchimedeanGammaIntegral box.σ₀ box.T pw`. -/
theorem normalized_guinandWeilVerticalIntegral_eq_prime_add_archimedean
    (box : GuinandWeilBox) (hav : avoidsTrivialGammaPoles box.σ₀)
    (pw : PaleyWienerTestFunction) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        guinandWeilVerticalIntegral box (weilZetaContourIntegrand pw) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw.reflect (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      verticalArchimedeanGammaIntegral box.σ₀ box.T pw := by
  have hgt1 : 1 < 1 / 2 + box.σ₀ := by linarith [box.hσ₀]
  -- Reflect the left vertical integral across `y ↦ -y` onto `1 - ((1/2 + σ₀) + i y)`:
  have hleft_refl :
      -(∫ y : ℝ in (-box.T)..box.T,
          weilZetaContourIntegrand pw ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-box.T)..box.T,
        (weilZetaContourIntegrand pw.reflect (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
          (gammaRLogDeriv (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
            gammaRLogDeriv (1 - (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
          loopMellinFourierTransform pw.reflect.f
            (criticalStripToSpectral (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    rw [← intervalIntegral_neg_symm
      (fun y : ℝ => weilZetaContourIntegrand pw ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) box.T,
      ← intervalIntegral.integral_neg]
    congr 1
    ext y
    have hpt : (box.leftRe : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        1 - (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      unfold GuinandWeilBox.leftRe
      apply Complex.ext
      · simp; ring
      · simp
    unfold weilZetaContourIntegrand
    rw [hpt, criticalStripToSpectral_one_sub, ← loopMellinFourierTransform_reflect,
        ← neg_mul, zetaLogDeriv_one_sub_rightVertical box.hσ₀ hav y]
    ring
  -- Continuity & interval integrability of the two summands:
  have hcont_spec : Continuous (fun y : ℝ =>
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
    (differentiable_loopMellinFourierTransform_spectral pw.reflect).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hcont_zeta : Continuous (fun y : ℝ =>
      zetaLogDeriv (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have hd : DifferentiableOn ℂ zetaLogDeriv {s : ℂ | 1 < s.re} := fun s hs =>
      (differentiableAt_zetaLogDeriv (by intro h1; rw [h1] at hs; simp at hs)
        (riemannZeta_ne_zero_of_one_le_re hs.le)).differentiableWithinAt
    exact hd.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => by simpa using hgt1)
  have hcont_g1 : Continuous (fun y : ℝ =>
      gammaRLogDeriv (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have hd : DifferentiableOn ℂ gammaRLogDeriv {s : ℂ | 0 < s.re} := fun s hs =>
      (differentiableAt_gammaRLogDeriv (Complex.Gammaℝ_ne_zero_of_re_pos hs)).differentiableWithinAt
    exact hd.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => by simp; linarith [box.hσ₀])
  have hcont_g2 : Continuous (fun y : ℝ =>
      gammaRLogDeriv (1 - (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    have hd : DifferentiableOn ℂ gammaRLogDeriv {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0} :=
      fun w hw => (differentiableAt_gammaRLogDeriv (fun h0 => hw (by simp [h0]))).differentiableWithinAt
    exact hd.continuousOn.comp_continuous
      (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      (fun y => inv_ne_zero (gammaR_one_sub_rightVertical_ne_zero hav y))
  have hint_prime : IntervalIntegrable (fun y : ℝ =>
      weilZetaContourIntegrand pw.reflect (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      volume (-box.T) box.T :=
    (hcont_zeta.mul hcont_spec).intervalIntegrable _ _
  have hint_arch : IntervalIntegrable (fun y : ℝ =>
      (gammaRLogDeriv (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
        gammaRLogDeriv (1 - (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
      loopMellinFourierTransform pw.reflect.f
        (criticalStripToSpectral (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      volume (-box.T) box.T :=
    ((hcont_g1.add hcont_g2).mul hcont_spec).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_prime hint_arch] at hleft_refl
  unfold guinandWeilVerticalIntegral verticalArchimedeanGammaIntegral GuinandWeilBox.rightRe
  have hstep :
      Complex.I * (∫ y : ℝ in (-box.T)..box.T,
          weilZetaContourIntegrand pw (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-box.T)..box.T,
          weilZetaContourIntegrand pw ((box.leftRe : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * (∫ y : ℝ in (-box.T)..box.T,
          weilZetaContourIntegrand pw (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (-(∫ y : ℝ in (-box.T)..box.T,
          weilZetaContourIntegrand pw ((box.leftRe : ℂ) + (y : ℂ) * Complex.I))) := by ring
  rw [hstep, hleft_refl]
  ring

/-- **Asymptotic Vertical Contour Reduction Theorem (`T → +∞`):**
Discharges the entire prime-orbit contribution `-explicitPrimeOrbitTrace pw.f`
unconditionally from `guinandWeilVerticalIntegral`: for any constant width `σ₀ > 1/2`
avoiding trivial Gamma poles, once `verticalArchimedeanGammaIntegral σ₀ T pw → A_lim`,
the full normalized vertical contour integral converges directly to
`A_lim - explicitPrimeOrbitTrace pw.f`. -/
theorem tendsto_normalized_guinandWeilVerticalIntegral_of_archimedean_limit
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hav : avoidsTrivialGammaPoles σ₀)
    (pw : PaleyWienerTestFunction) {A_lim : ℂ}
    (hArch : Tendsto (fun T : ℝ => verticalArchimedeanGammaIntegral σ₀ T pw) atTop (𝓝 A_lim)) :
    Tendsto
      (fun T : ℝ =>
        if hT : 0 < T then
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral ⟨σ₀, T, hσ₀, hT⟩ (weilZetaContourIntegrand pw)
        else 0)
      atTop
      (𝓝 (A_lim - explicitPrimeOrbitTrace pw.f)) := by
  have hPrime := tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace pw hσ₀
  have hSum := hPrime.add hArch
  have hlim_eq : -explicitPrimeOrbitTrace pw.f + A_lim = A_lim - explicitPrimeOrbitTrace pw.f := by
    ring
  rw [hlim_eq] at hSum
  refine hSum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [dite_eq_left hT]
  exact (normalized_guinandWeilVerticalIntegral_eq_prime_add_archimedean ⟨σ₀, T, hσ₀, hT⟩ hav pw).symm

end GeometricSingularityLoop
