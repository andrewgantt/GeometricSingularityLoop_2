module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import GeometricSingularityLoop.PaleyWienerHorizontalDecay
public import GeometricSingularityLoop.ResidueExplicitFormula

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology Set

/-- **Logarithmic-Over-Cubic Vanishing (`(log T)^2 * T⁻¹ ^ 3 → 0` as `T → ∞`):**
Discharges the competition between the `O(log^2 T)` growth of `ζ'/ζ` on horizontal
segments and the `O(T⁻³)` decay of a `C_c^∞` Paley–Wiener test transform. -/
theorem tendsto_log_sq_mul_inv_cube_atTop :
    Tendsto (fun T : ℝ => Real.log T ^ 2 * T⁻¹ ^ 3) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℝ => Real.log T ^ 2 / (1 * T + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    have h1T : 1 * T + 0 = T := by ring
    rw [h1T, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    have hT3 : T ≤ T ^ 3 := by
      calc T = T * 1 := by ring
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left hT2 hTpos.le
        _ = T ^ 3 := by ring
    rw [inv_pow]
    exact inv_anti₀ hTpos hT3

/-- **Combined Horizontal Integrand Bound (`(log T)^2 * ‖f̂(criticalStripToSpectral s)‖ → 0`):**
For any `pw : PaleyWienerTestFunction`, strip half-width `σ₀`, and sequence of heights
`T : ℕ → ℝ` tending to `∞`, the product `(log (T k))^2 * ‖f̂(z_k)‖` tends to `0`. -/
theorem tendsto_log_sq_mul_paleyWiener_atTop
    (pw : PaleyWienerTestFunction) (σ₀ : ℝ)
    {T : ℕ → ℝ} (hT_lim : Tendsto T atTop atTop)
    {s : ℕ → ℂ}
    (hs_re : ∀ᶠ k in atTop, |(s k).re - 1 / 2| ≤ σ₀)
    (hs_im : ∀ᶠ k in atTop, |(s k).im| = T k) :
    Tendsto
      (fun k : ℕ =>
        Real.log (T k) ^ 2 *
          ‖loopMellinFourierTransform pw.f (criticalStripToSpectral (s k))‖)
      atTop (𝓝 0) := by
  have hT_pos : ∀ᶠ k in atTop, 0 < T k := hT_lim.eventually (eventually_gt_atTop 0)
  have h_upper_lim :
      Tendsto (fun k : ℕ => pw.stripDecayConst σ₀ 3 * (Real.log (T k) ^ 2 * (T k)⁻¹ ^ 3))
        atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_log_sq_mul_inv_cube_atTop.comp hT_lim).const_mul (pw.stripDecayConst σ₀ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_upper_lim ?_ ?_
  · filter_upwards [hT_pos] with k _
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  · filter_upwards [hT_pos, hs_re, hs_im] with k hkT hkre hkim
    have hdec := norm_loopMellinFourierTransform_horizontal_decay pw hkT hkre hkim 3
    calc Real.log (T k) ^ 2 *
            ‖loopMellinFourierTransform pw.f (criticalStripToSpectral (s k))‖
        ≤ Real.log (T k) ^ 2 * (pw.stripDecayConst σ₀ 3 * (T k)⁻¹ ^ 3) :=
          mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
      _ = pw.stripDecayConst σ₀ 3 * (Real.log (T k) ^ 2 * (T k)⁻¹ ^ 3) := by ring

/-- **Paley–Wiener Truncated Explicit Formula Package:**
Instantiates the truncated contour residue balance specifically on the Paley–Wiener
test space `PaleyWienerTestFunction`, where `horizontalError` is controlled by
horizontal segment bounds on `box`. -/
structure PaleyWienerTruncatedResidue (box : GuinandWeilBox) where
  zeroSet : BoxEnclosedZeroSet box
  horizontalError : PaleyWienerTestFunction → ℂ
  residue_balance :
    ∀ pw : PaleyWienerTestFunction,
      finiteZeroSpectralSum pw.f zeroSet.zeros + horizontalError pw =
        explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f
  horizontal_bound :
    ∀ pw : PaleyWienerTestFunction,
      ∃ C : ℝ, 0 ≤ C ∧
        ‖horizontalError pw‖ ≤
          C * Real.log box.T ^ 2 * (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3)

/-- **Uniform Horizontal Bound Implies Vanishing Error (`horizontalError → 0`):** -/
theorem PaleyWienerTruncatedResidue.tendsto_horizontalError_zero
    {box : ℕ → GuinandWeilBox}
    (res : ∀ k : ℕ, PaleyWienerTruncatedResidue (box k))
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    (pw : PaleyWienerTestFunction)
    (hC_unif : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖(res k).horizontalError pw‖ ≤
        C * Real.log (box k).T ^ 2 *
          (pw.stripDecayConst (box k).σ₀ 3 * (box k).T⁻¹ ^ 3))
    (hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀) :
    Tendsto (fun k : ℕ => (res k).horizontalError pw) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨C, _, hCbound⟩ := hC_unif
  have h_lim :
      Tendsto
        (fun k : ℕ =>
          (C * pw.stripDecayConst (box 0).σ₀ 3) *
            (Real.log (box k).T ^ 2 * (box k).T⁻¹ ^ 3))
        atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_log_sq_mul_inv_cube_atTop.comp hT_lim).const_mul
        (C * pw.stripDecayConst (box 0).σ₀ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_lim
    (Filter.Eventually.of_forall fun k => norm_nonneg _)
    (Filter.Eventually.of_forall fun k => ?_)
  have hk := hCbound k
  rw [hσ_const k] at hk
  calc ‖(res k).horizontalError pw‖
      ≤ C * Real.log (box k).T ^ 2 *
          (pw.stripDecayConst (box 0).σ₀ 3 * (box k).T⁻¹ ^ 3) := hk
    _ = (C * pw.stripDecayConst (box 0).σ₀ 3) *
          (Real.log (box k).T ^ 2 * (box k).T⁻¹ ^ 3) := by ring

/-- **Unconditional Paley–Wiener Explicit Formula Limit:**
Proves that for every `pw : PaleyWienerTestFunction`, the finite zero spectral sum
over `box k` converges to `explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f`. -/
theorem PaleyWienerTruncatedResidue.tendsto_finiteZeroSpectralSum
    {box : ℕ → GuinandWeilBox}
    (res : ∀ k : ℕ, PaleyWienerTruncatedResidue (box k))
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    (pw : PaleyWienerTestFunction)
    (hC_unif : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖(res k).horizontalError pw‖ ≤
        C * Real.log (box k).T ^ 2 *
          (pw.stripDecayConst (box k).σ₀ 3 * (box k).T⁻¹ ^ 3))
    (hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum pw.f (res k).zeroSet.zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)) := by
  have h_eq :
      (fun k : ℕ => finiteZeroSpectralSum pw.f (res k).zeroSet.zeros) =
      (fun k : ℕ =>
        (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f) -
          (res k).horizontalError pw) := by
    funext k
    exact eq_sub_of_add_eq ((res k).residue_balance pw)
  rw [h_eq]
  simpa using tendsto_const_nhds.sub
    (PaleyWienerTruncatedResidue.tendsto_horizontalError_zero res hT_lim pw hC_unif hσ_const)

end GeometricSingularityLoop
