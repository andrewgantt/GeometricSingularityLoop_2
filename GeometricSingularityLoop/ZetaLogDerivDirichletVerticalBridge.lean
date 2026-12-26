module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GeometricSingularityLoop.CauchyResidueRectangleBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology ArithmeticFunction

/-- **Exact Right-Half-Plane Dirichlet Series Identity (`Re(s) > 1`):**
Connects `zetaLogDeriv s = ζ'(s) / ζ(s)` unconditionally to Mathlib's von Mangoldt
L-series `-LSeries (fun n => (Λ(n) : ℂ)) s` on `{s : ℂ | 1 < s.re}`. -/
theorem zetaLogDeriv_eq_neg_LSeries_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    zetaLogDeriv s = -LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  unfold zetaLogDeriv
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -_root_.deriv riemannZeta s / riemannZeta s at h
  rw [h]
  ring

/-- **Termwise `tsum` Expansion of `zetaLogDeriv` on `Re(s) > 1`:** -/
theorem zetaLogDeriv_eq_neg_tsum_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    zetaLogDeriv s =
      -∑' n : ℕ, LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n := by
  rw [zetaLogDeriv_eq_neg_LSeries_vonMangoldt hs]
  rfl

/-- **Exact Norm of Each von Mangoldt Dirichlet Term (`‖Λ(n) / n^s‖ = Λ(n) / n^{Re(s)}`):** -/
theorem norm_LSeries_term_vonMangoldt (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ =
      if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

/-- **Summability of the Real Majorant `∑' n, Λ(n) / n^σ` for `1 < σ`:** -/
theorem summable_vonMangoldt_majorant {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have hs : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  have hnorm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖) :=
    hs.norm
  convert hnorm using 1
  ext n
  rw [norm_LSeries_term_vonMangoldt]
  simp

/-- **Canonical Uniform Half-Plane Bound Constant (`C_Λ(σ₁) = ∑' n, Λ(n) / n^{σ₁}`):** -/
noncomputable def zetaLogDerivHalfPlaneConst (σ₁ : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁

/-- Nonnegativity of `zetaLogDerivHalfPlaneConst σ₁`. -/
theorem zetaLogDerivHalfPlaneConst_nonneg (σ₁ : ℝ) :
    0 ≤ zetaLogDerivHalfPlaneConst σ₁ := by
  unfold zetaLogDerivHalfPlaneConst
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **Unconditional Uniform Half-Plane Bound (`1 < σ₁ ≤ Re(s) → ‖ζ'(s)/ζ(s)‖ ≤ C_Λ(σ₁)`):**
Completely independent of `Im(s)`! Permanently bounds `zetaLogDeriv` along the entire
right vertical line `Re(s) = box.rightRe > 1` and along the right segment `[σ₁, box.rightRe]`
of every horizontal contour edge. -/
theorem norm_zetaLogDeriv_le_of_re_ge {σ₁ : ℝ} (hσ₁ : 1 < σ₁) {s : ℂ} (hs : σ₁ ≤ s.re) :
    ‖zetaLogDeriv s‖ ≤ zetaLogDerivHalfPlaneConst σ₁ := by
  have hs1 : 1 < s.re := lt_of_lt_of_le hσ₁ hs
  rw [zetaLogDeriv_eq_neg_tsum_vonMangoldt hs1, norm_neg]
  have hsumm :
      Summable (fun n : ℕ =>
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
  have hmaj : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁) :=
    summable_vonMangoldt_majorant hσ₁
  calc ‖∑' n : ℕ, LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ zetaLogDerivHalfPlaneConst σ₁ := by
        unfold zetaLogDerivHalfPlaneConst
        refine hsumm.tsum_le_tsum (fun n => ?_) hmaj
        rw [norm_LSeries_term_vonMangoldt]
        by_cases hn : n = 0
        · simp [hn]
        · rw [ite_eq_right hn, ite_eq_right hn]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
          have hrpow : (n : ℝ) ^ σ₁ ≤ (n : ℝ) ^ s.re :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hs
          exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_pos_of_pos hn_pos σ₁) hrpow

/-- **Unconditional Right-Vertical-Edge Uniform Bound on Every `GuinandWeilBox`:** -/
theorem norm_zetaLogDeriv_rightVertical_le (box : GuinandWeilBox) (y : ℝ) :
    ‖zetaLogDeriv ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      zetaLogDerivHalfPlaneConst box.rightRe := by
  have hgt1 : 1 < box.rightRe := by
    unfold GuinandWeilBox.rightRe; linarith [box.hσ₀]
  exact norm_zetaLogDeriv_le_of_re_ge hgt1 (by simp)

/-- **Unconditional Right-Half-Plane Horizontal `log² T` Bound (`T ≥ e`, `1 < σ₁ ≤ x`):**
Permanently discharges `hzeta_top` on the right segment `x ∈ [σ₁, box.rightRe]` of every
horizontal contour edge with constant `zetaLogDerivHalfPlaneConst σ₁`. -/
theorem norm_zetaLogDeriv_right_horizontal_le_log_sq
    {σ₁ T x : ℝ} (hσ₁ : 1 < σ₁) (hT : Real.exp 1 ≤ T) (hx : σ₁ ≤ x) :
    ‖zetaLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I)‖ ≤
      zetaLogDerivHalfPlaneConst σ₁ * Real.log T ^ 2 := by
  have h1 : ‖zetaLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I)‖ ≤ zetaLogDerivHalfPlaneConst σ₁ :=
    norm_zetaLogDeriv_le_of_re_ge hσ₁ (by simp [hx])
  have hlog : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at this
  have hsq : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hC : 0 ≤ zetaLogDerivHalfPlaneConst σ₁ := zetaLogDerivHalfPlaneConst_nonneg σ₁
  nlinarith

/-- **Unconditional Right-Vertical-Edge Term-by-Term Dirichlet Series Integration:**
On the right vertical line `Re(s) = box.rightRe > 1`, the contour integral of
`weilZetaContourIntegrand pw` over `y ∈ [-box.T, box.T]` commutes unconditionally
with the infinite von Mangoldt Dirichlet sum `∑' n : ℕ` (via `hasSum_integral_of_summable_integral_norm`),
directly bridging the right vertical contour to the prime-power orbit series. -/
theorem rightVertical_integral_eq_neg_tsum_vonMangoldt
    (box : GuinandWeilBox) (pw : PaleyWienerTestFunction) :
    (∫ y : ℝ in (-box.T)..box.T,
        weilZetaContourIntegrand pw ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) =
      -∑' n : ℕ,
        ∫ y : ℝ in (-box.T)..box.T,
          LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
            ((box.rightRe : ℂ) + (y : ℂ) * Complex.I) n *
          loopMellinFourierTransform pw.f
            (criticalStripToSpectral ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) := by
  have hgt1 : 1 < box.rightRe := by
    unfold GuinandWeilBox.rightRe; linarith [box.hσ₀]
  have hle_T : -box.T ≤ box.T := by linarith [box.hT]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((box.rightRe : ℂ) + (y : ℂ) * Complex.I) n *
    loopMellinFourierTransform pw.f
      (criticalStripToSpectral ((box.rightRe : ℂ) + (y : ℂ) * Complex.I))
  have hcont_spec :
      Continuous (fun y : ℝ =>
        loopMellinFourierTransform pw.f
          (criticalStripToSpectral ((box.rightRe : ℂ) + (y : ℂ) * Complex.I))) :=
    (differentiable_loopMellinFourierTransform_spectral pw).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hcont_F : ∀ n : ℕ, Continuous (F n) := by
    intro n
    dsimp only [F]
    refine Continuous.mul ?_ hcont_spec
    by_cases hn : n = 0
    · subst hn
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      refine continuous_const.div ?_ (fun y => ?_)
      · refine Continuous.cpow continuous_const
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) ?_
        intro y
        left
        exact_mod_cast Nat.pos_of_ne_zero hn
      · rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨hn0, _⟩
        exact hn (Nat.cast_eq_zero.mp hn0)
  -- Uniform bound `M` on `‖f̂(criticalStripToSpectral (rightRe + I y))‖` for `y ∈ [-T, T]`:
  have hcompact : IsCompact (Icc (-box.T) box.T) := isCompact_Icc
  have hnonempty : (Icc (-box.T) box.T).Nonempty := ⟨0, by linarith [box.hT], box.hT.le⟩
  obtain ⟨y₀, _, hy₀⟩ := hcompact.exists_isMaxOn hnonempty hcont_spec.norm.continuousOn
  let M : ℝ := ‖loopMellinFourierTransform pw.f
    (criticalStripToSpectral ((box.rightRe : ℂ) + (y₀ : ℂ) * Complex.I))‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hF_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Icc (-box.T) box.T →
      ‖F n y‖ ≤ (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ box.rightRe) * M := by
    intro n y hy
    dsimp only [F]
    rw [norm_mul, norm_LSeries_term_vonMangoldt]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hterm_nn : 0 ≤ (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ box.rightRe) := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [ite_eq_right hn]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact mul_le_mul_of_nonneg_left (hy₀ hy) hterm_nn
  -- Convert `intervalIntegral` to `setIntegral` on `Ioc (-box.T) box.T`:
  rw [intervalIntegral.integral_of_le hle_T]
  have hrewrite_rhs :
      (∑' n : ℕ, ∫ y : ℝ in (-box.T)..box.T, F n y) =
      ∑' n : ℕ, ∫ y : ℝ in Ioc (-box.T) box.T, F n y := by
    congr 1; ext n; exact intervalIntegral.integral_of_le hle_T
  change (∫ y : ℝ in Ioc (-box.T) box.T,
      weilZetaContourIntegrand pw ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) =
    -∑' n : ℕ, ∫ y : ℝ in (-box.T)..box.T, F n y
  rw [hrewrite_rhs]
  have hintegrand_eq :
      (fun y : ℝ => weilZetaContourIntegrand pw ((box.rightRe : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => -(∑' n : ℕ, F n y) := by
    ext y
    unfold weilZetaContourIntegrand
    have hre : 1 < ((box.rightRe : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hgt1
    rw [zetaLogDeriv_eq_neg_tsum_vonMangoldt hre, neg_mul]
    congr 1
    rw [← tsum_mul_right]
  rw [hintegrand_eq, MeasureTheory.integral_neg]
  congr 1
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc (-box.T) box.T)) := fun n =>
    (hcont_F n).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hF_sum : Summable (fun n : ℕ => ∫ y : ℝ in Ioc (-box.T) box.T, ‖F n y‖) := by
    have hmaj : Summable (fun n : ℕ =>
        ((if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ box.rightRe) * M) *
          (2 * box.T)) :=
      ((summable_vonMangoldt_majorant hgt1).mul_right M).mul_right (2 * box.T)
    refine hmaj.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    have hconst_int :
        (∫ _y : ℝ in Ioc (-box.T) box.T,
          (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ box.rightRe) * M) =
        ((if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ box.rightRe) * M) *
          (2 * box.T) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le hle_T]
      ring
    rw [← hconst_int]
    refine MeasureTheory.setIntegral_mono_on (hF_int n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc ?_
    intro y hy
    exact hF_bound n y (Ioc_subset_Icc_self hy)
  exact (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm

end GeometricSingularityLoop
