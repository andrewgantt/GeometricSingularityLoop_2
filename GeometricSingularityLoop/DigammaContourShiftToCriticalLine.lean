module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import GeometricSingularityLoop.DigammaArchimedeanDensityBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology

/-- **Exact Simple-Pole Extraction for `gammaRLogDeriv (1 - s)` at `s = 1`:**
Follows directly from `gammaRLogDeriv_add_two` (Module 121):
`Γℝ'/Γℝ(1 - s) = Γℝ'/Γℝ(3 - s) + (s - 1)⁻¹`. -/
theorem gammaRLogDeriv_one_sub_pole_extract
    {s : ℂ} (hs1 : s ≠ 1) (hG1 : Complex.Gammaℝ (1 - s) ≠ 0) :
    gammaRLogDeriv (1 - s) = gammaRLogDeriv (3 - s) + (s - 1)⁻¹ := by
  have hw0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h := gammaRLogDeriv_add_two hw0 hG1
  have h3 : (1 - s) + 2 = 3 - s := by ring
  rw [h3] at h
  have hinv : -((1 - s)⁻¹) = (s - 1)⁻¹ := by
    rw [← inv_neg]
    congr 1; ring
  linear_combination -h + hinv

/-- **Holomorphicity of the Pole-Extracted Gamma Kernel on the Open Strip `0 < Re(s) < 3`:** -/
theorem differentiableOn_gammaRLogDeriv_add_three_sub :
    DifferentiableOn ℂ (fun s : ℂ => gammaRLogDeriv s + gammaRLogDeriv (3 - s))
      {s : ℂ | 0 < s.re ∧ s.re < 3} := by
  intro s hs
  have hd1 : DifferentiableAt ℂ gammaRLogDeriv s :=
    differentiableAt_gammaRLogDeriv (Complex.Gammaℝ_ne_zero_of_re_pos hs.1)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => gammaRLogDeriv (3 - w)) s := by
    have h3 : 0 < (3 - s).re := by simp; linarith [hs.2]
    exact (differentiableAt_gammaRLogDeriv (Complex.Gammaℝ_ne_zero_of_re_pos h3)).comp s
      (differentiableAt_const (3 : ℂ) |>.sub differentiableAt_id)
  exact (hd1.add hd2).differentiableWithinAt

/-- **Critical-Line Reality of the Symmetric Gamma Kernel (`Γℝ'/Γℝ(1/2 + i t) + Γℝ'/Γℝ(1/2 - i t)`):**
Along the critical line `s = 1/2 + i t`, `1 - s = conj s`, so the sum is purely real
and equals `2 * Re(Γℝ'/Γℝ(1/2 + i t)) = -log π + Re(ψ(1/4 + i t / 2))`. -/
theorem gammaRLogDeriv_criticalLine_sum_eq_real (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    gammaRLogDeriv s + gammaRLogDeriv (1 - s) =
      ((2 * (gammaRLogDeriv s).re : ℝ) : ℂ) := by
  dsimp only
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have h1s : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  rw [h1s, gammaRLogDeriv_conj hG, Complex.add_conj]

/-- **Explicit Digamma Form of the Critical-Line Archimedean Spectral Density:** -/
theorem gammaRLogDeriv_criticalLine_re_eq_digamma (t : ℝ) :
    2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re =
      -Real.log Real.pi + (digamma (((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re := by
  have hG : Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [gammaRLogDeriv_eq_neg_half_log_pi_add_half_digamma hG]
  have hhalf : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2 =
      ((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hhalf]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
    zero_div, zero_mul, sub_zero]
  ring

/-- **Critical-Line Archimedean Gamma Contour Integral (`Re(s) = 1/2`, `y ∈ [-T, T]`):** -/
noncomputable def criticalLineArchimedeanGammaIntegral
    (T : ℝ) (pw : PaleyWienerTestFunction) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I * ∫ y : ℝ in (-T)..T,
      ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
      loopMellinFourierTransform pw.reflect.f (y : ℂ))

/-- **Horizontal Contour Error on the Half-Strip Shift Rectangle `[1/2, 1/2 + σ₀] × [-T, T]`:** -/
noncomputable def shiftHorizontalArchimedeanError
    (σ₀ T : ℝ) (pw : PaleyWienerTestFunction) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀),
        (gammaRLogDeriv ((x : ℂ) + (-T : ℝ) * Complex.I) +
          gammaRLogDeriv (1 - ((x : ℂ) + (-T : ℝ) * Complex.I))) *
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral ((x : ℂ) + (-T : ℝ) * Complex.I))) -
      (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀),
        (gammaRLogDeriv ((x : ℂ) + (T : ℝ) * Complex.I) +
          gammaRLogDeriv (1 - ((x : ℂ) + (T : ℝ) * Complex.I))) *
        loopMellinFourierTransform pw.reflect.f
          (criticalStripToSpectral ((x : ℂ) + (T : ℝ) * Complex.I))))

/-- **General Simple-Pole Rectangular Winding Formula on `[a, b] × [-T, T]`:**
Proves unconditionally for any `a < w.re < b` and `-T < w.im < T` that the counterclockwise
rectangular boundary integral of `(s - w)⁻¹` around `[a, b] × [-T, T]` equals `2πi`. -/
theorem rectBoundary_inv_sub_eq_two_pi_I
    {a b T : ℝ} {w : ℂ}
    (haw : a < w.re) (hwb : w.re < b) (hTw1 : -T < w.im) (hTw2 : w.im < T) :
    ((∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * Complex.I - w)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * Complex.I - w)⁻¹)) +
    (Complex.I * (∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) -
      Complex.I * (∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * Complex.I - w)⁻¹)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hy_bot : (-T) ≠ w.im := by linarith
  have hy_top : T ≠ w.im := by linarith
  have hx_left : a ≠ w.re := by linarith
  have hx_right : b ≠ w.re := by linarith
  have hcont_h : ∀ y : ℝ, y ≠ w.im →
      Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) := fun y hy =>
    Continuous.inv₀
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
      (fun x h0 => hy (by have := congrArg Complex.im h0; simp at this; linarith))
  have hcont_v : ∀ x : ℝ, x ≠ w.re →
      Continuous (fun y : ℝ => Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) := fun x hx =>
    continuous_const.mul <| Continuous.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      (fun y h0 => hx (by have := congrArg Complex.re h0; simp at this; linarith))
  have hbot :
      (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * Complex.I - w)⁻¹) =
        horizPolePrim w (-T) b - horizPolePrim w (-T) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_horizPolePrim w hy_bot x)
      ((hcont_h (-T) hy_bot).intervalIntegrable _ _)
  have htop :
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * Complex.I - w)⁻¹) =
        horizPolePrim w T b - horizPolePrim w T a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_horizPolePrim w hy_top x)
      ((hcont_h T hy_top).intervalIntegrable _ _)
  have hright :
      Complex.I * (∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) =
        vertPolePrim w b T - vertPolePrim w b (-T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_vertPolePrim w hx_right y)
      ((hcont_v b hx_right).intervalIntegrable _ _)
  have hleft :
      Complex.I * (∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * Complex.I - w)⁻¹) =
        vertPolePrim w a T - vertPolePrim w a (-T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_vertPolePrim w hx_left y)
      ((hcont_v a hx_left).intervalIntegrable _ _)
  rw [hbot, htop, hright, hleft]
  set u₁ : ℝ := w.re - a
  set u₂ : ℝ := b - w.re
  set v₁ : ℝ := w.im - (-T)
  set v₂ : ℝ := T - w.im
  have hu₁ : 0 < u₁ := by dsimp [u₁]; linarith
  have hu₂ : 0 < u₂ := by dsimp [u₂]; linarith
  have hv₁ : 0 < v₁ := by dsimp [v₁]; linarith
  have hv₂ : 0 < v₂ := by dsimp [v₂]; linarith
  have h_corner : ∀ p q : ℝ, 0 < p → 0 < q →
      Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
    intro p q hp hq
    have hinv : q / p = (p / q)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos hp hq)]
    ring
  have hc1 := h_corner u₂ v₁ hu₂ hv₁
  have hc2 := h_corner u₁ v₁ hu₁ hv₁
  have hc3 := h_corner u₂ v₂ hu₂ hv₂
  have hc4 := h_corner u₁ v₂ hu₁ hv₂
  have ha1 : (b - w.re) / (-T - w.im) = -(u₂ / v₁) := by
    dsimp [u₂, v₁]; rw [← div_neg]; congr 1; ring
  have ha2 : (a - w.re) / (-T - w.im) = u₁ / v₁ := by
    dsimp [u₁, v₁]; rw [show a - w.re = -u₁ by dsimp [u₁]; ring,
      show -T - w.im = -v₁ by dsimp [v₁]; ring, neg_div_neg_eq]
  have ha3 : (b - w.re) / (T - w.im) = u₂ / v₂ := rfl
  have ha4 : (a - w.re) / (T - w.im) = -(u₁ / v₂) := by
    dsimp [u₁, v₂]; rw [← neg_div]; congr 1; ring
  have ha5 : (T - w.im) / (b - w.re) = v₂ / u₂ := rfl
  have ha6 : (-T - w.im) / (b - w.re) = -(v₁ / u₂) := by
    dsimp [v₁, u₂]; rw [← neg_div]; congr 1; ring
  have ha7 : (T - w.im) / (a - w.re) = -(v₂ / u₁) := by
    dsimp [v₂, u₁]; rw [← div_neg]; congr 1; ring
  have ha8 : (-T - w.im) / (a - w.re) = v₁ / u₁ := by
    dsimp [v₁, u₁]; rw [show -T - w.im = -v₁ by dsimp [v₁]; ring,
      show a - w.re = -u₁ by dsimp [u₁]; ring, neg_div_neg_eq]
  unfold horizPolePrim vertPolePrim
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
      Real.arctan_neg, Real.arctan_neg, Real.arctan_neg, Real.arctan_neg]
  apply Complex.ext
  · simp; ring
  · simp; linarith

/-- **Exact Unconditional Contour Shift of `verticalArchimedeanGammaIntegral` to the Critical Line:**
For any `σ₀ ∈ (1/2, 5/2)` (e.g. `σ₀ = 1`) and any `T > 0`, shifting the vertical contour
from `Re(s) = 1/2 + σ₀` onto the critical line `Re(s) = 1/2` crosses the single simple pole
of `Γℝ'/Γℝ(1 - s)` at `s = 1`, extracting the exact pole residue `loopMellinFourierTransform pw.f (I / 2)`
plus the purely real-kernel critical-line integral `criticalLineArchimedeanGammaIntegral T pw`
minus the horizontal edge error `shiftHorizontalArchimedeanError σ₀ T pw`. -/
theorem verticalArchimedeanGammaIntegral_contour_shift_to_criticalLine
    {σ₀ T : ℝ} (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 5 / 2) (hT : 0 < T)
    (pw : PaleyWienerTestFunction) :
    verticalArchimedeanGammaIntegral σ₀ T pw =
      loopMellinFourierTransform pw.f (Complex.I / 2) +
        criticalLineArchimedeanGammaIntegral T pw -
        shiftHorizontalArchimedeanError σ₀ T pw := by
  let F : ℂ → ℂ := fun s => loopMellinFourierTransform pw.reflect.f (criticalStripToSpectral s)
  have hF_diff : Differentiable ℂ F := differentiable_loopMellinFourierTransform_spectral pw.reflect
  have hF1 : F 1 = loopMellinFourierTransform pw.f (Complex.I / 2) := by
    dsimp only [F]
    rw [loopMellinFourierTransform_reflect]
    congr 1
    unfold criticalStripToSpectral
    apply Complex.ext
    · simp [div_I]
    · simp [div_I]; norm_num
  let H : ℂ → ℂ := fun s =>
    (gammaRLogDeriv s + gammaRLogDeriv (3 - s)) * F s + dslope F 1 s
  let G : ℂ → ℂ := fun s =>
    (gammaRLogDeriv s + gammaRLogDeriv (1 - s)) * F s
  have hH_diff : DifferentiableOn ℂ H (Icc (1 / 2 : ℝ) (1 / 2 + σ₀) ×ℂ Icc (-T) T) := by
    have hsub : Icc (1 / 2 : ℝ) (1 / 2 + σ₀) ×ℂ Icc (-T) T ⊆ {s : ℂ | 0 < s.re ∧ s.re < 3} := by
      rintro s ⟨⟨hre1, hre2⟩, _⟩
      exact ⟨by linarith, by linarith⟩
    have h1 := (differentiableOn_gammaRLogDeriv_add_three_sub.mono hsub).mul
      hF_diff.differentiableOn
    have h2 : DifferentiableOn ℂ (dslope F 1) (Icc (1 / 2 : ℝ) (1 / 2 + σ₀) ×ℂ Icc (-T) T) := by
      have hU : DifferentiableOn ℂ (dslope F 1) Set.univ :=
        (Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
          hF_diff.differentiableOn
      exact hU.mono (Set.subset_univ _)
    exact h1.add h2
  -- Cauchy–Goursat vanishing of `H` on `[1/2, 1/2 + σ₀] × [-T, T]`:
  have hH_zero :
      ((∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), H ((x : ℂ) + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), H ((x : ℂ) + (T : ℝ) * Complex.I))) +
      (Complex.I * (∫ y : ℝ in (-T)..T, H (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (-T : ℝ) * Complex.I
    let w : ℂ := ((1 / 2 + σ₀ : ℝ) : ℂ) + (T : ℝ) * Complex.I
    have hrect : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im =
        Icc (1 / 2 : ℝ) (1 / 2 + σ₀) ×ℂ Icc (-T) T := by
      have hz_re : z.re = 1 / 2 := by simp [z]
      have hw_re : w.re = 1 / 2 + σ₀ := by simp [w]
      have hz_im : z.im = -T := by simp [z]
      have hw_im : w.im = T := by simp [w]
      rw [hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z w
      (by rw [hrect]; exact hH_diff)
    have hz_re : z.re = 1 / 2 := by simp [z]
    have hw_re : w.re = 1 / 2 + σ₀ := by simp [w]
    have hz_im : z.im = -T := by simp [z]
    have hw_im : w.im = T := by simp [w]
    simp only [hz_re, hw_re, hz_im, hw_im, Complex.ofReal_neg, smul_eq_mul] at hcauchy
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hcauchy
  -- Pointwise decomposition `G s = F 1 * (s - 1)⁻¹ + H s` on the boundary of `[1/2, 1/2 + σ₀] × [-T, T]`:
  have hdecomp : ∀ s : ℂ, s ≠ 1 → 0 < s.re → s.re < 3 → G s = F 1 * (s - 1)⁻¹ + H s := by
    intro s hs1 hs0 hs3
    have hG1 : Complex.Gammaℝ (1 - s) ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre := congrArg Complex.re hn
      simp at hre
      rcases n with _ | _ | n
      · simp at hn
        exact hs1 (by linear_combination -hn)
      · simp at hre; linarith
      · have : (2 : ℝ) * ((n + 2 : ℕ) : ℝ) ≥ 4 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hdslope : dslope F 1 s = (F s - F 1) * (s - 1)⁻¹ := by
      rw [dslope_of_ne F hs1, slope_def_field, div_eq_mul_inv]
    dsimp only [G, H]
    rw [gammaRLogDeriv_one_sub_pole_extract hs1 hG1, hdslope]
    ring
  -- Boundary integrability of `s ↦ F 1 * (s - 1)⁻¹` and `H`:
  have hle_x : (1 / 2 : ℝ) ≤ 1 / 2 + σ₀ := by linarith
  have hle_y : -T ≤ T := by linarith
  have hcont_H := hH_diff.continuousOn
  have hH_int_bot : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (-T : ℝ) * Complex.I)) volume (1 / 2) (1 / 2 + σ₀) :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hle_x]
      exact hcont_H.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun x hx => ⟨by simpa using hx, by simp [hle_y]⟩))
  have hH_int_top : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (T : ℝ) * Complex.I)) volume (1 / 2) (1 / 2 + σ₀) :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hle_x]
      exact hcont_H.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun x hx => ⟨by simpa using hx, by simp [hle_y]⟩))
  have hH_int_right : IntervalIntegrable (fun y : ℝ => H (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hle_y]
      exact hcont_H.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (fun y hy => ⟨by simp; linarith, by simpa using hy⟩))
  have hH_int_left : IntervalIntegrable (fun y : ℝ => H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hle_y]
      exact hcont_H.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (fun y hy => ⟨by simp; linarith, by simpa using hy⟩))
  have hP_int_bot : IntervalIntegrable (fun x : ℝ => F 1 * ((x : ℂ) + (-T : ℝ) * Complex.I - 1)⁻¹) volume (1 / 2) (1 / 2 + σ₀) :=
    (continuous_const.mul (Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
      (fun x h0 => by have := congrArg Complex.im h0; simp at this; linarith))).intervalIntegrable _ _
  have hP_int_top : IntervalIntegrable (fun x : ℝ => F 1 * ((x : ℂ) + (T : ℝ) * Complex.I - 1)⁻¹) volume (1 / 2) (1 / 2 + σ₀) :=
    (continuous_const.mul (Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
      (fun x h0 => by have := congrArg Complex.im h0; simp at this; linarith))).intervalIntegrable _ _
  have hP_int_right : IntervalIntegrable (fun y : ℝ => F 1 * (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)⁻¹) volume (-T) T :=
    (continuous_const.mul (Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith))).intervalIntegrable _ _
  have hP_int_left : IntervalIntegrable (fun y : ℝ => F 1 * (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)⁻¹) volume (-T) T :=
    (continuous_const.mul (Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith))).intervalIntegrable _ _
  -- Rewrite each of the 4 edges of `G` as `F 1 * (s - 1)⁻¹ + H s`:
  have hG_bot :
      (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (-T : ℝ) * Complex.I)) =
      F 1 * (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), ((x : ℂ) + (-T : ℝ) * Complex.I - 1)⁻¹) +
        (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), H ((x : ℂ) + (-T : ℝ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hP_int_bot hH_int_bot]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle_x] at hx
    exact hdecomp _ (by intro h0; have := congrArg Complex.im h0; simp at this; linarith)
      (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
  have hG_top :
      (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (T : ℝ) * Complex.I)) =
      F 1 * (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), ((x : ℂ) + (T : ℝ) * Complex.I - 1)⁻¹) +
        (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), H ((x : ℂ) + (T : ℝ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hP_int_top hH_int_top]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle_x] at hx
    exact hdecomp _ (by intro h0; have := congrArg Complex.im h0; simp at this; linarith)
      (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
  have hG_right :
      (∫ y : ℝ in (-T)..T, G (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      F 1 * (∫ y : ℝ in (-T)..T, (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)⁻¹) +
        (∫ y : ℝ in (-T)..T, H (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hP_int_right hH_int_right]
    refine intervalIntegral.integral_congr fun y _ =>
      hdecomp _ (by intro h0; have := congrArg Complex.re h0; simp at this; linarith)
        (by simp; linarith) (by simp; linarith)
  have hG_left :
      (∫ y : ℝ in (-T)..T, G (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      F 1 * (∫ y : ℝ in (-T)..T, (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)⁻¹) +
        (∫ y : ℝ in (-T)..T, H (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hP_int_left hH_int_left]
    refine intervalIntegral.integral_congr fun y _ =>
      hdecomp _ (by intro h0; have := congrArg Complex.re h0; simp at this)
        (by simp) (by simp; norm_num)
  have hwind := rectBoundary_inv_sub_eq_two_pi_I (a := 1 / 2) (b := 1 / 2 + σ₀) (T := T) (w := 1)
    (by simp; norm_num) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hG_total :
      ((∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (-T : ℝ) * Complex.I)) -
        (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (T : ℝ) * Complex.I))) +
      (Complex.I * (∫ y : ℝ in (-T)..T, G (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, G (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      F 1 * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hG_bot, hG_top, hG_right, hG_left]
    linear_combination F 1 * hwind + hH_zero
  -- Match left edge `G (1/2 + i y)` with `criticalLineArchimedeanGammaIntegral`:
  have hleft_match :
      (∫ y : ℝ in (-T)..T, G (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-T)..T,
        ((2 * (gammaRLogDeriv ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [G, F]
    have hhalfC : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    have hspec : criticalStripToSpectral ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = (y : ℂ) := by
      apply Complex.ext
      · simp [criticalStripToSpectral_re]
      · simp [criticalStripToSpectral_im]
    rw [hhalfC, gammaRLogDeriv_criticalLine_sum_eq_real y, hspec]
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hnorm := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) hG_total
  rw [show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (F 1 * (2 * (Real.pi : ℂ) * Complex.I)) =
        F 1 * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)) by ring,
      inv_mul_cancel₀ h2piI_ne, mul_one, hF1] at hnorm
  unfold verticalArchimedeanGammaIntegral criticalLineArchimedeanGammaIntegral
    shiftHorizontalArchimedeanError
  rw [← hleft_match]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (Complex.I * ∫ y : ℝ in (-T)..T, G (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
    loopMellinFourierTransform pw.f (Complex.I / 2) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ in (-T)..T, G (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (-T : ℝ) * Complex.I)) -
          (∫ x : ℝ in (1 / 2 : ℝ)..(1 / 2 + σ₀), G ((x : ℂ) + (T : ℝ) * Complex.I)))
  linear_combination hnorm

end GeometricSingularityLoop
