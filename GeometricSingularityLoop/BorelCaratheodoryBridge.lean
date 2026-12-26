module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral
public import GeometricSingularityLoop.SingleFieldGuinandWeilClosure

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Borel–Carathéodory Theorem (Value Bound on an Open Disk):**
If `f : ℂ → ℂ` is holomorphic on `Metric.ball c R` (`0 < R`) and satisfies `(f z).re ≤ M`
for all `z ∈ Metric.ball c R`, then for every `z ∈ Metric.ball c R`:
`‖f z - f c‖ ≤ (2 * ‖z - c‖ / (R - ‖z - c‖)) * (M - (f c).re)`. -/
theorem borel_caratheodory_norm_sub
    {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hre : ∀ z ∈ Metric.ball c R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    ‖f z - f c‖ ≤ (2 * ‖z - c‖ / (R - ‖z - c‖)) * (M - (f c).re) := by
  have hz_lt : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hden_pos : 0 < R - ‖z - c‖ := by linarith
  have hA_nn : 0 ≤ M - (f c).re := by linarith [hre c (Metric.mem_ball_self hR)]
  -- Prove the bound for every `A' = (M - (f c).re) + ε > 0`, then let `ε → 0⁺`
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ‖f z - f c‖ ≤ (2 * ‖z - c‖ / (R - ‖z - c‖)) * (M - (f c).re + ε) := by
    intro ε hε
    let A' : ℝ := M - (f c).re + ε
    have hA'_pos : 0 < A' := by dsimp [A']; linarith
    let g : ℂ → ℂ := fun w => (f w - f c) / ((2 * A' : ℂ) - (f w - f c))
    have hden_ne : ∀ w ∈ Metric.ball c R, (2 * A' : ℂ) - (f w - f c) ≠ 0 := by
      intro w hw h0
      have hre0 := congrArg Complex.re h0
      have hw_re : (f w).re ≤ M := hre w hw
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
        Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre0
      dsimp [A'] at hre0
      linarith
    have hg_diff : DifferentiableOn ℂ g (Metric.ball c R) := by
      intro w hw
      have hd1 : DifferentiableWithinAt ℂ (fun u => f u - f c) (Metric.ball c R) w :=
        (hf w hw).sub (differentiableWithinAt_const _)
      have hd2 : DifferentiableWithinAt ℂ (fun u => (2 * A' : ℂ) - (f u - f c)) (Metric.ball c R) w :=
        (differentiableWithinAt_const _).sub hd1
      exact hd1.div hd2 (hden_ne w hw)
    have hg_c : g c = 0 := by simp [g]
    have hg_maps : MapsTo g (Metric.ball c R) (Metric.closedBall (g c) 1) := by
      intro w hw
      rw [hg_c, Metric.mem_closedBall, dist_zero_right]
      dsimp only [g]
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
      set u : ℂ := f w - f c
      have hu_re : u.re ≤ A' := by
        change (f w - f c).re ≤ M - (f c).re + ε
        rw [Complex.sub_re]
        linarith [hre w hw]
      have hsq : Complex.normSq u ≤ Complex.normSq ((2 * A' : ℂ) - u) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.mul_im]
        nlinarith
      rw [Complex.norm_def, Complex.norm_def]
      exact Real.sqrt_le_sqrt hsq
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg_diff hg_maps hz
    rw [hg_c, dist_zero_right, dist_eq_norm] at hschwarz
    have hg_le : ‖g z‖ ≤ ‖z - c‖ / R := by
      simpa [one_div, div_eq_mul_inv, mul_comm] using hschwarz
    have hg_lt1 : ‖g z‖ < 1 := lt_of_le_of_lt hg_le ((div_lt_one hR).mpr hz_lt)
    have h1g_ne : (1 : ℂ) + g z ≠ 0 := by
      intro h0
      have hnorm : ‖g z‖ = 1 := by
        have : g z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    have hsolve : f z - f c = (2 * A' : ℂ) * g z / (1 + g z) := by
      have hdne := hden_ne z hz
      dsimp only [g]
      field_simp [hdne, h1g_ne]
      ring
    have h1g_lb : (R - ‖z - c‖) / R ≤ ‖(1 : ℂ) + g z‖ := by
      have hrev : 1 - ‖g z‖ ≤ ‖(1 : ℂ) + g z‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + g z‖ + ‖-(g z)‖ := by
          calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) + g z) + -(g z)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [norm_one, norm_neg] at htri
        linarith
      have hsub : (R - ‖z - c‖) / R = 1 - ‖z - c‖ / R := by
        field_simp [hR.ne']
      linarith
    have h1g_pos : 0 < (R - ‖z - c‖) / R := div_pos hden_pos hR
    rw [hsolve, norm_div, norm_mul]
    have h2A_norm : ‖(2 * A' : ℂ)‖ = 2 * A' := by
      rw [show (2 * A' : ℂ) = ((2 * A' : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [h2A_norm]
    calc 2 * A' * ‖g z‖ / ‖(1 : ℂ) + g z‖
        ≤ (2 * A' * (‖z - c‖ / R)) / ((R - ‖z - c‖) / R) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hg_le (by linarith)) h1g_pos h1g_lb
      _ = (2 * ‖z - c‖ / (R - ‖z - c‖)) * A' := by
          field_simp [hR.ne', hden_pos.ne']
  -- Let `ε → 0⁺`
  by_contra hlt
  push Not at hlt
  set C : ℝ := 2 * ‖z - c‖ / (R - ‖z - c‖)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  by_cases hC0 : C = 0
  · have h1 := h_eps 1 zero_lt_one
    rw [hC0, zero_mul] at h1 hlt
    linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    let ε : ℝ := (‖f z - f c‖ - C * (M - (f c).re)) / (2 * C)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := h_eps ε hε_pos
    have hmul : C * (M - (f c).re + ε) = (‖f z - f c‖ + C * (M - (f c).re)) / 2 := by
      dsimp only [ε]
      field_simp [hC_pos.ne']
      ring
    change ‖f z - f c‖ ≤ C * (M - (f c).re + ε) at h1
    rw [hmul] at h1
    linarith

/-- **Borel–Carathéodory Theorem (Derivative Bound on Concentric Closed Disk `‖z - c‖ ≤ r < R`):**
If `f : ℂ → ℂ` is holomorphic on `Metric.ball c R` with `(f w).re ≤ M` on `Metric.ball c R`,
then for every `0 ≤ r < R` and every `z ∈ Metric.closedBall c r`:
`‖deriv f z‖ ≤ (8 * R / (R - r) ^ 2) * (M - (f c).re)`. -/
theorem borel_caratheodory_norm_deriv
    {f : ℂ → ℂ} {c : ℂ} {R r M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hre : ∀ w ∈ Metric.ball c R, (f w).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall c r) :
    ‖_root_.deriv f z‖ ≤ (8 * R / (R - r) ^ 2) * (M - (f c).re) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hz_le : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let δ : ℝ := (R - r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hA_nn : 0 ≤ M - (f c).re := by linarith [hre c (Metric.mem_ball_self hR)]
  -- `closedBall z δ ⊆ ball c R` since `r + (R - r)/2 = (r + R)/2 < R`
  have hsub : Metric.closedBall z δ ⊆ Metric.ball c R := by
    intro w hw
    have hw_le : ‖w - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ δ + r := add_le_add hw_le hz_le
      _ < R := by dsimp [δ]; linarith
  have hdiff_cl : DiffContOnCl ℂ (fun w => f w - f c) (Metric.ball z δ) := by
    have hdiff_on : DifferentiableOn ℂ (fun w => f w - f c) (Metric.closedBall z δ) :=
      (hf.mono hsub).sub (differentiableOn_const _)
    exact ⟨hdiff_on.mono Metric.ball_subset_closedBall,
      by rw [closure_ball z hδ_pos.ne']; exact hdiff_on.continuousOn⟩
  have hsphere : ∀ w ∈ Metric.sphere z δ,
      ‖f w - f c‖ ≤ (4 * R / (R - r)) * (M - (f c).re) := by
    intro w hw
    have hw_eq : ‖w - z‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_mem : w ∈ Metric.ball c R := hsub (Metric.sphere_subset_closedBall hw)
    have hw_le : ‖w - c‖ ≤ (r + R) / 2 := by
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ δ + r := by linarith
        _ = (r + R) / 2 := by dsimp [δ]; ring
    have hbc := borel_caratheodory_norm_sub hR hf hre hw_mem
    have hfrac : 2 * ‖w - c‖ / (R - ‖w - c‖) ≤ 4 * R / (R - r) := by
      have hden1 : 0 < R - ‖w - c‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    exact le_trans hbc (mul_le_mul_of_nonneg_right hfrac hA_nn)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ_pos hdiff_cl hsphere
  have hderiv_eq : _root_.deriv (fun w => f w - f c) z = _root_.deriv f z :=
    deriv_sub_const (f c)
  rw [hderiv_eq] at hcauchy
  have hsimp : (4 * R / (R - r)) * (M - (f c).re) / δ =
      (8 * R / (R - r) ^ 2) * (M - (f c).re) := by
    have hne : R - r ≠ 0 := by linarith
    dsimp [δ]
    field_simp [hne]
    ring
  linarith

/-- **Rectangle-Inside-Ball Geometric Helper:**
If `z ∈ ball c R` and `‖w - z‖ < R - ‖z - c‖`, then the closed coordinate rectangle
`[[z.re, w.re]] ×ℂ [[c.im, z.im]]` lies inside `Metric.ball c R`. -/
theorem reProdIm_subset_ball_of_near
    {c z w : ℂ} {R : ℝ} (hw : ‖w - z‖ < R - ‖z - c‖) :
    (Set.uIcc z.re w.re ×ℂ Set.uIcc c.im z.im) ⊆ Metric.ball c R := by
  intro u hu
  rw [Metric.mem_ball, dist_eq_norm]
  have hu_re : |u.re - c.re| ≤ |z.re - c.re| + |w.re - z.re| := by
    rcases Set.mem_uIcc.mp hu.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]
      have hz1 : -|z.re - c.re| ≤ z.re - c.re := neg_abs_le _
      have hz2 : z.re - c.re ≤ |z.re - c.re| := le_abs_self _
      have hw1 : -|w.re - z.re| ≤ w.re - z.re := neg_abs_le _
      have hw2 : w.re - z.re ≤ |w.re - z.re| := le_abs_self _
      constructor <;> linarith
    · rw [abs_le]
      have hz1 : -|z.re - c.re| ≤ z.re - c.re := neg_abs_le _
      have hz2 : z.re - c.re ≤ |z.re - c.re| := le_abs_self _
      have hw1 : -|w.re - z.re| ≤ w.re - z.re := neg_abs_le _
      have hw2 : w.re - z.re ≤ |w.re - z.re| := le_abs_self _
      constructor <;> linarith
  have hu_im : |u.im - c.im| ≤ |z.im - c.im| := by
    rcases Set.mem_uIcc.mp hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hsq : ‖u - c‖ ^ 2 ≤ (‖z - c‖ + ‖w - z‖) ^ 2 := by
    have hnorm_u : ‖u - c‖ ^ 2 = (u.re - c.re) ^ 2 + (u.im - c.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hnorm_z : ‖z - c‖ ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hre_sq : (u.re - c.re) ^ 2 ≤ (|z.re - c.re| + |w.re - z.re|) ^ 2 := by
      rw [← sq_abs (u.re - c.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_re 2
    have him_sq : (u.im - c.im) ^ 2 ≤ (z.im - c.im) ^ 2 := by
      rw [← sq_abs (u.im - c.im), ← sq_abs (z.im - c.im)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_im 2
    have hz_re_le : |z.re - c.re| ≤ ‖z - c‖ := by
      simpa using Complex.abs_re_le_norm (z - c)
    have hw_re_le : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa using Complex.abs_re_le_norm (w - z)
    have hz_re_sq : |z.re - c.re| ^ 2 = (z.re - c.re) ^ 2 := sq_abs _
    have hw_re_sq : |w.re - z.re| ^ 2 ≤ ‖w - z‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hw_re_le 2
    nlinarith [norm_nonneg (z - c), norm_nonneg (w - z), abs_nonneg (z.re - c.re), abs_nonneg (w.re - z.re)]
  have hle : ‖u - c‖ ≤ ‖z - c‖ + ‖w - z‖ := by
    nlinarith [norm_nonneg (u - c), norm_nonneg (z - c), norm_nonneg (w - z)]
  linarith

/-- **Unconditional Holomorphic Primitive on Any Open Disk `Metric.ball c R`:**
Every function `h` complex-differentiable on `Metric.ball c R` admits an exact holomorphic
antiderivative `P` on `Metric.ball c R` with `P c = 0` and `∀ z ∈ ball c R, HasDerivAt P (h z) z`,
constructed explicitly by L-shaped contour integration and Cauchy–Goursat on rectangles. -/
theorem exists_holomorphic_primitive_on_ball
    {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball c R)) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ ∀ z ∈ Metric.ball c R, HasDerivAt P (h z) z := by
  let P : ℂ → ℂ := fun z =>
    (∫ x : ℝ in c.re..z.re, h ((x : ℂ) + (c.im : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c.im..z.im, h ((z.re : ℂ) + (y : ℂ) * Complex.I))
  refine ⟨P, by simp [P], fun z hz => ?_⟩
  have hz_lt : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hcont_h : ContinuousOn h (Metric.ball c R) := hh.continuousOn
  have hcont_at : ContinuousAt h z := hcont_h.continuousAt (Metric.isOpen_ball.mem_nhds hz)
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hcont_at (ε / 2) (by linarith)
  let δ : ℝ := min ((R - ‖z - c‖) / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  filter_upwards [Metric.ball_mem_nhds z hδ_pos] with w hw
  have hw_lt : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_ball : ‖w - z‖ < R - ‖z - c‖ := lt_of_lt_of_le hw_lt (le_trans (min_le_left _ _) (by linarith))
  have hw_δ1 : 2 * ‖w - z‖ < δ₁ := by
    have : ‖w - z‖ < δ₁ / 2 := lt_of_lt_of_le hw_lt (min_le_right _ _)
    linarith
  have hrect_sub : (Set.uIcc z.re w.re ×ℂ Set.uIcc c.im z.im) ⊆ Metric.ball c R :=
    reProdIm_subset_ball_of_near hw_ball
  -- Apply Cauchy–Goursat on `[z.re, w.re] × [c.im, z.im]`
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    ((z.re : ℂ) + (c.im : ℂ) * Complex.I) ((w.re : ℂ) + (z.im : ℂ) * Complex.I)
    (by
      have hre1 : ((z.re : ℂ) + (c.im : ℂ) * Complex.I).re = z.re := by simp
      have him1 : ((z.re : ℂ) + (c.im : ℂ) * Complex.I).im = c.im := by simp
      have hre2 : ((w.re : ℂ) + (z.im : ℂ) * Complex.I).re = w.re := by simp
      have him2 : ((w.re : ℂ) + (z.im : ℂ) * Complex.I).im = z.im := by simp
      rw [hre1, him1, hre2, him2]
      exact hh.mono hrect_sub)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hcauchy
  -- Horizontal segment `c.re .. w.re` splits at `z.re`
  have hseg_h : ∀ x ∈ Set.uIcc c.re z.re ∪ Set.uIcc z.re w.re,
      ((x : ℂ) + (c.im : ℂ) * Complex.I) ∈ Metric.ball c R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_eq : ‖((x : ℂ) + (c.im : ℂ) * Complex.I) - c‖ = |x - c.re| := by
      have heq : ((x : ℂ) + (c.im : ℂ) * Complex.I) - c = ((x - c.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    rcases hx with hx1 | hx2
    · have : |x - c.re| ≤ |z.re - c.re| := by
        rcases Set.mem_uIcc.mp hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hz_re : |z.re - c.re| ≤ ‖z - c‖ := by simpa using Complex.abs_re_le_norm (z - c)
      linarith
    · exact by
        have hmem : ((x : ℂ) + (c.im : ℂ) * Complex.I) ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc c.im z.im :=
          ⟨by simpa using hx2, by simp⟩
        have hmb := hrect_sub hmem
        rw [Metric.mem_ball, dist_eq_norm, hnorm_eq] at hmb
        exact hmb
  have hint_cz : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (c.im : ℂ) * Complex.I)) volume c.re z.re :=
    (hcont_h.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => hseg_h x (Or.inl hx))).intervalIntegrable
  have hint_zw : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (c.im : ℂ) * Complex.I)) volume z.re w.re :=
    (hcont_h.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => hseg_h x (Or.inr hx))).intervalIntegrable
  have hadd_x := intervalIntegral.integral_add_adjacent_intervals hint_cz hint_zw
  -- Vertical segment `c.im .. w.im` at `w.re` splits at `z.im`
  have hseg_v1 : ∀ y ∈ Set.uIcc c.im z.im,
      ((w.re : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball c R := fun y hy =>
    hrect_sub ⟨by simp, by simpa using hy⟩
  have hseg_v2 : ∀ y ∈ Set.uIcc z.im w.im,
      ((w.re : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball c R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hdist_z : ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ ≤ ‖w - z‖ := by
      have hy_le : |y - z.im| ≤ |w.im - z.im| := by
        rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hsq : ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
        have hysq : (y - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
          rw [← sq_abs (y - z.im), ← sq_abs (w.im - z.im)]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
        nlinarith
      nlinarith [norm_nonneg (((w.re : ℂ) + (y : ℂ) * Complex.I) - z), norm_nonneg (w - z)]
    calc ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - c‖
        = ‖(((w.re : ℂ) + (y : ℂ) * Complex.I) - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ ‖w - z‖ + ‖z - c‖ := by linarith
      _ < R := by linarith
  have hint_v1 : IntervalIntegrable (fun y : ℝ => h ((w.re : ℂ) + (y : ℂ) * Complex.I)) volume c.im z.im :=
    (hcont_h.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      hseg_v1).intervalIntegrable
  have hint_v2 : IntervalIntegrable (fun y : ℝ => h ((w.re : ℂ) + (y : ℂ) * Complex.I)) volume z.im w.im :=
    (hcont_h.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      hseg_v2).intervalIntegrable
  have hadd_y := intervalIntegral.integral_add_adjacent_intervals hint_v1 hint_v2
  have hP_diff :
      P w - P z =
        (∫ x : ℝ in z.re..w.re, h ((x : ℂ) + (z.im : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in z.im..w.im, h ((w.re : ℂ) + (y : ℂ) * Complex.I)) := by
    dsimp only [P]
    rw [← hadd_x, ← hadd_y]
    linear_combination hcauchy
  have hlin_eq :
      (w - z) * h z =
        (∫ _x : ℝ in z.re..w.re, h z) + Complex.I * (∫ _y : ℝ in z.im..w.im, h z) := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
        Complex.real_smul, Complex.real_smul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + Complex.I * ((w.im - z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]
    ring
  have hint_hz_x : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (z.im : ℂ) * Complex.I)) volume z.re w.re :=
    (hcont_h.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => hrect_sub ⟨by simpa using hx, by simp⟩)).intervalIntegrable
  have herr_eq :
      P w - P z - (w - z) * h z =
        (∫ x : ℝ in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)) +
          Complex.I * (∫ y : ℝ in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z)) := by
    rw [hP_diff, hlin_eq,
        intervalIntegral.integral_sub hint_hz_x intervalIntegrable_const,
        intervalIntegral.integral_sub hint_v2 intervalIntegrable_const]
    ring
  have hnorm_x :
      ‖∫ x : ℝ in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)‖ ≤
        (ε / 2) * |w.re - z.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx_u : x ∈ Set.uIcc z.re w.re := Set.uIoc_subset_uIcc hx
    have hdist : dist ((x : ℂ) + (z.im : ℂ) * Complex.I) z < δ₁ := by
      rw [dist_eq_norm]
      have heq : ((x : ℂ) + (z.im : ℂ) * Complex.I) - z = ((x - z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hle : |x - z.re| ≤ |w.re - z.re| := by
        rcases Set.mem_uIcc.mp hx_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hw_re : |w.re - z.re| ≤ ‖w - z‖ := by simpa using Complex.abs_re_le_norm (w - z)
      linarith
    exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ hdist)
  have hnorm_y :
      ‖∫ y : ℝ in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z)‖ ≤
        (ε / 2) * |w.im - z.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy_u : y ∈ Set.uIcc z.im w.im := Set.uIoc_subset_uIcc hy
    have hdist : dist ((w.re : ℂ) + (y : ℂ) * Complex.I) z < δ₁ := by
      rw [dist_eq_norm]
      have hy_le : |y - z.im| ≤ |w.im - z.im| := by
        rcases Set.mem_uIcc.mp hy_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have htri : ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ ≤ |w.re - z.re| + |y - z.im| := by
        have heq : ((w.re : ℂ) + (y : ℂ) * Complex.I) - z =
            ((w.re - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [heq]
        calc ‖((w.re - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I‖
            ≤ ‖((w.re - z.re : ℝ) : ℂ)‖ + ‖((y - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |w.re - z.re| + |y - z.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
      have hw_re : |w.re - z.re| ≤ ‖w - z‖ := by simpa using Complex.abs_re_le_norm (w - z)
      have hw_im : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
      linarith
    exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ hdist)
  have hw_re : |w.re - z.re| ≤ ‖w - z‖ := by simpa using Complex.abs_re_le_norm (w - z)
  have hw_im : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
  have hsmul : (w - z) • h z = (w - z) * h z := smul_eq_mul _ _
  rw [hsmul, herr_eq]
  calc ‖(∫ x : ℝ in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)) +
          Complex.I * (∫ y : ℝ in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z))‖
      ≤ ‖∫ x : ℝ in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)‖ +
          ‖Complex.I * (∫ y : ℝ in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z))‖ :=
        norm_add_le _ _
    _ = ‖∫ x : ℝ in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)‖ +
          ‖∫ y : ℝ in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (ε / 2) * |w.re - z.re| + (ε / 2) * |w.im - z.im| := add_le_add hnorm_x hnorm_y
    _ ≤ (ε / 2) * ‖w - z‖ + (ε / 2) * ‖w - z‖ := by nlinarith
    _ = ε * ‖w - z‖ := by ring

/-- **Unconditional Holomorphic Logarithm on Any Open Disk `Metric.ball c R`:**
If `G : ℂ → ℂ` is holomorphic and non-vanishing on `Metric.ball c R` (`0 < R`), then there
exists `L : ℂ → ℂ` holomorphic on `Metric.ball c R` with `Complex.exp (L z) = G z` and
`HasDerivAt L (deriv G z / G z) z` for every `z ∈ Metric.ball c R`. -/
theorem exists_holomorphic_log_on_ball
    {G : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (Metric.ball c R))
    (hG_ne : ∀ z ∈ Metric.ball c R, G z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (L z) = G z) ∧
      (∀ z ∈ Metric.ball c R, HasDerivAt L (_root_.deriv G z / G z) z) := by
  have hlog_diff : DifferentiableOn ℂ (fun z => _root_.deriv G z / G z) (Metric.ball c R) := by
    intro z hz
    have ha : AnalyticAt ℂ G z := hG.analyticAt (Metric.isOpen_ball.mem_nhds hz)
    exact (ha.deriv.div ha (hG_ne z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨P, hPc, hP_deriv⟩ := exists_holomorphic_primitive_on_ball hlog_diff
  let L : ℂ → ℂ := fun z => Complex.log (G c) + P z
  have hL_deriv : ∀ z ∈ Metric.ball c R, HasDerivAt L (_root_.deriv G z / G z) z := fun z hz =>
    (hP_deriv z hz).const_add (Complex.log (G c))
  have hL_diff : DifferentiableOn ℂ L (Metric.ball c R) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  -- Show `q(z) = G(z) * exp(-L(z))` has zero derivative on the convex disk `ball c R`
  let q : ℂ → ℂ := fun z => G z * Complex.exp (-L z)
  have hq_deriv : ∀ z ∈ Metric.ball c R, HasDerivAt q 0 z := fun z hz => by
    have hdG : HasDerivAt G (_root_.deriv G z) z :=
      (hG.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdE : HasDerivAt (fun w => Complex.exp (-L w))
        (Complex.exp (-L z) * -(_root_.deriv G z / G z)) z :=
      ((hL_deriv z hz).neg).cexp
    have hmul := hdG.mul hdE
    convert hmul using 1
    have hGz : G z ≠ 0 := hG_ne z hz
    field_simp [hGz]
    ring
  have hq_const : ∀ z ∈ Metric.ball c R, q z = q c := fun z hz =>
    (convex_ball c R : Convex ℝ (Metric.ball c R)).is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        have hfd : HasFDerivWithinAt q (0 : ℂ →L[ℝ] ℂ) (Metric.ball c R) w := by
          simpa using ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
        exact hfd.fderivWithin (Metric.isOpen_ball.uniqueDiffOn w hw))
      hz (Metric.mem_ball_self hR)
  have hqc : q c = 1 := by
    dsimp only [q, L]
    rw [hPc, add_zero, Complex.exp_neg, Complex.exp_log (hG_ne c (Metric.mem_ball_self hR))]
    exact mul_inv_cancel₀ (hG_ne c (Metric.mem_ball_self hR))
  refine ⟨L, hL_diff, fun z hz => ?_, hL_deriv⟩
  have hqz : G z * Complex.exp (-L z) = 1 := by rw [← hqc]; exact hq_const z hz
  rw [Complex.exp_neg] at hqz
  have hexp_ne : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
    _ = (G z * (Complex.exp (L z))⁻¹) * Complex.exp (L z) := by rw [hqz]
    _ = G z := by rw [mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

/-- **Borel–Carathéodory Logarithmic-Derivative Bound for Zero-Free Holomorphic Functions on Disks:**
If `G : ℂ → ℂ` is holomorphic and non-vanishing on `Metric.ball c R` with `‖G w‖ ≤ K` on
`Metric.ball c R`, then for every `0 ≤ r < R` and every `z ∈ Metric.closedBall c r`:
`‖deriv G z / G z‖ ≤ (8 * R / (R - r) ^ 2) * Real.log (K / ‖G c‖)`. -/
theorem borel_caratheodory_logDeriv_zeroFree
    {G : ℂ → ℂ} {c : ℂ} {R r K : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hG : DifferentiableOn ℂ G (Metric.ball c R))
    (hG_ne : ∀ w ∈ Metric.ball c R, G w ≠ 0)
    (hK : ∀ w ∈ Metric.ball c R, ‖G w‖ ≤ K)
    {z : ℂ} (hz : z ∈ Metric.closedBall c r) :
    ‖_root_.deriv G z / G z‖ ≤ (8 * R / (R - r) ^ 2) * Real.log (K / ‖G c‖) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hGc_pos : 0 < ‖G c‖ := norm_pos_iff.mpr (hG_ne c (Metric.mem_ball_self hR))
  have hK_pos : 0 < K := lt_of_lt_of_le hGc_pos (hK c (Metric.mem_ball_self hR))
  obtain ⟨L, hL_diff, hL_exp, hL_deriv⟩ := exists_holomorphic_log_on_ball hR hG hG_ne
  have hL_re_le : ∀ w ∈ Metric.ball c R, (L w).re ≤ Real.log K := fun w hw => by
    have hnorm : Real.exp (L w).re = ‖G w‖ := by
      rw [← hL_exp w hw, Complex.norm_exp]
    have hle : Real.exp (L w).re ≤ K := by rw [hnorm]; exact hK w hw
    exact (Real.le_log_iff_exp_le hK_pos).mpr hle
  have hL_re_c : (L c).re = Real.log ‖G c‖ := by
    have hnorm : Real.exp (L c).re = ‖G c‖ := by
      rw [← hL_exp c (Metric.mem_ball_self hR), Complex.norm_exp]
    rw [← hnorm, Real.log_exp]
  have hz_ball : z ∈ Metric.ball c R :=
    Metric.closedBall_subset_ball hrR hz
  have hbc := borel_caratheodory_norm_deriv hr hrR hL_diff hL_re_le hz
  rw [(hL_deriv z hz_ball).deriv, hL_re_c,
      ← Real.log_div hK_pos.ne' hGc_pos.ne'] at hbc
  exact hbc

end GeometricSingularityLoop
