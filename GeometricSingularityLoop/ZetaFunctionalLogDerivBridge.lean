module

public import GeometricSingularityLoop.PaleyWienerVerticalFourierInversion

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped ContDiff

/-- **Logarithmic Derivative of the Real Gamma Factor (`Γℝ'(s) / Γℝ(s)`):** -/
noncomputable def gammaRLogDeriv (s : ℂ) : ℂ :=
  _root_.deriv Complex.Gammaℝ s / Complex.Gammaℝ s

/-- **Logarithmic Derivative of the Completed Riemann Zeta Function (`Λ'(s) / Λ(s)`):** -/
noncomputable def completedZetaLogDeriv (s : ℂ) : ℂ :=
  _root_.deriv completedRiemannZeta s / completedRiemannZeta s

/-- **Unconditional Differentiability of `Complex.Gammaℝ` Away from Non-Positive Even Integers:**
Follows directly from `Complex.differentiable_Gammaℝ_inv` and `Gammaℝ s ≠ 0`. -/
theorem differentiableAt_Gammaℝ_of_ne_zero {s : ℂ} (hG : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hinv : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gammaℝ w)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv s
  have hinv_ne : (Complex.Gammaℝ s)⁻¹ ≠ 0 := inv_ne_zero hG
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((Complex.Gammaℝ w)⁻¹)⁻¹) s := hinv.inv hinv_ne
  simpa only [inv_inv] using hd

/-- **Unconditional Reflection Antisymmetry of `completedZetaLogDeriv` (`Λ'/Λ(1 - s) = -Λ'/Λ(s)`):**
Proved directly by differentiating Mathlib's `completedRiemannZeta_one_sub`. -/
theorem completedZetaLogDeriv_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedZetaLogDeriv (1 - s) = -completedZetaLogDeriv s := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hd1 : HasDerivAt completedRiemannZeta (_root_.deriv completedRiemannZeta (1 - s)) (1 - s) :=
    (differentiableAt_completedZeta h1s0 h1s1).hasDerivAt
  have hd_sub : HasDerivAt (fun w : ℂ => 1 - w) (-1 : ℂ) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hd_comp : HasDerivAt (fun w : ℂ => completedRiemannZeta (1 - w))
      (_root_.deriv completedRiemannZeta (1 - s) * (-1)) s :=
    hd1.comp s hd_sub
  have hfun : (fun w : ℂ => completedRiemannZeta (1 - w)) = completedRiemannZeta := by
    ext w; exact completedRiemannZeta_one_sub w
  rw [hfun] at hd_comp
  have hderiv_eq : _root_.deriv completedRiemannZeta s =
      -_root_.deriv completedRiemannZeta (1 - s) := by
    have h := hd_comp.deriv
    linear_combination h
  unfold completedZetaLogDeriv
  rw [completedRiemannZeta_one_sub s, hderiv_eq]
  ring

/-- **Unconditional Decomposition `Λ'/Λ(s) = ζ'/ζ(s) + Γℝ'/Γℝ(s)`:**
Valid at every `s ≠ 0, 1` where `riemannZeta s ≠ 0` and `Complex.Gammaℝ s ≠ 0`. -/
theorem completedZetaLogDeriv_eq_zetaLogDeriv_add_gammaRLogDeriv
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) (hG : Complex.Gammaℝ s ≠ 0) :
    completedZetaLogDeriv s = zetaLogDeriv s + gammaRLogDeriv s := by
  have hd_z : HasDerivAt riemannZeta (_root_.deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have hd_G : HasDerivAt Complex.Gammaℝ (_root_.deriv Complex.Gammaℝ s) s :=
    (differentiableAt_Gammaℝ_of_ne_zero hG).hasDerivAt
  have hd_prod : HasDerivAt (fun w : ℂ => riemannZeta w * Complex.Gammaℝ w)
      (_root_.deriv riemannZeta s * Complex.Gammaℝ s +
        riemannZeta s * _root_.deriv Complex.Gammaℝ s) s :=
    hd_z.mul hd_G
  have hopen_G : IsOpen {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0} :=
    isOpen_ne_fun Complex.differentiable_Gammaℝ_inv.continuous continuous_const
  have hopen : IsOpen (({(0 : ℂ)}ᶜ : Set ℂ) ∩ {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0}) :=
    isOpen_compl_singleton.inter hopen_G
  have hs_mem : s ∈ (({(0 : ℂ)}ᶜ : Set ℂ) ∩ {w : ℂ | (Complex.Gammaℝ w)⁻¹ ≠ 0}) :=
    ⟨hs0, inv_ne_zero hG⟩
  have hev : (fun w : ℂ => riemannZeta w * Complex.Gammaℝ w) =ᶠ[𝓝 s] completedRiemannZeta := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hs_mem) fun w hw => ?_
    have hwG : Complex.Gammaℝ w ≠ 0 := fun h0 => hw.2 (by simp [h0])
    rw [riemannZeta_def_of_ne_zero hw.1, div_mul_cancel₀ _ hwG]
  have hval : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hG]
  have hderiv : _root_.deriv completedRiemannZeta s =
      _root_.deriv riemannZeta s * Complex.Gammaℝ s +
        riemannZeta s * _root_.deriv Complex.Gammaℝ s :=
    (hd_prod.congr_of_eventuallyEq hev.symm).deriv
  unfold completedZetaLogDeriv zetaLogDeriv gammaRLogDeriv
  rw [hderiv, hval]
  field_simp [hz, hG]

/-- **Unconditional Logarithmic Derivative of Riemann's Functional Equation:**
At every `s ≠ 0, 1` where `ζ(s) ≠ 0`, `ζ(1 - s) ≠ 0`, `Γℝ(s) ≠ 0`, and `Γℝ(1 - s) ≠ 0`:
`ζ'/ζ(1 - s) + ζ'/ζ(s) = -(Γℝ'/Γℝ(s) + Γℝ'/Γℝ(1 - s))`. -/
theorem zetaLogDeriv_one_sub_add_zetaLogDeriv
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) (hz1 : riemannZeta (1 - s) ≠ 0)
    (hG : Complex.Gammaℝ s ≠ 0) (hG1 : Complex.Gammaℝ (1 - s) ≠ 0) :
    zetaLogDeriv (1 - s) + zetaLogDeriv s =
      -(gammaRLogDeriv s + gammaRLogDeriv (1 - s)) := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have h1 := completedZetaLogDeriv_eq_zetaLogDeriv_add_gammaRLogDeriv hs0 hs1 hz hG
  have h2 := completedZetaLogDeriv_eq_zetaLogDeriv_add_gammaRLogDeriv h1s0 h1s1 hz1 hG1
  have hsymm := completedZetaLogDeriv_one_sub hs0 hs1
  rw [h1, h2] at hsymm
  linear_combination hsymm

/-- **Unconditional Functional-Equation Identity Along the Right Vertical Line (`Re(s) > 1`, `Im(s) ≠ 0`):**
Automatically discharges all nonvanishing hypotheses (`ζ(s) ≠ 0`, `ζ(1-s) ≠ 0`, `Γℝ(s) ≠ 0`,
`Γℝ(1-s) ≠ 0`) for every `s` with `1 < s.re` and `s.im ≠ 0`! -/
theorem zetaLogDeriv_one_sub_of_one_lt_re_im_ne_zero
    {s : ℂ} (hre : 1 < s.re) (him : s.im ≠ 0) :
    -zetaLogDeriv (1 - s) =
      zetaLogDeriv s + gammaRLogDeriv s + gammaRLogDeriv (1 - s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at him; simp at him
  have hs1 : s ≠ 1 := by intro h; rw [h] at him; simp at him
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre.le
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hG1 : Complex.Gammaℝ (1 - s) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
    have h1im := congrArg Complex.im hn
    simp at h1im
    exact him h1im
  have hz1 : riemannZeta (1 - s) ≠ 0 := by
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    rw [riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub]
    refine div_ne_zero ?_ hG1
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    intro hcomp0
    exact hz (by rw [hcomp0, zero_div])
  have h := zetaLogDeriv_one_sub_add_zetaLogDeriv hs0 hs1 hz hz1 hG hG1
  linear_combination -h

/-- **Origin Reflection on `PaleyWienerTestFunction` (`u ↦ pw.f (-u)`):** -/
noncomputable def PaleyWienerTestFunction.reflect
    (pw : PaleyWienerTestFunction) : PaleyWienerTestFunction where
  f := fun u => pw.f (-u)
  A := pw.A
  hA := pw.hA
  smooth := pw.smooth.comp contDiff_neg
  support_subset := fun u hu => pw.support_subset (-u) (by simpa [abs_neg] using hu)

/-- **Reflection Flips the Spectral Sign (`(f(-·))^(z) = f̂(-z)`):** -/
theorem loopMellinFourierTransform_reflect
    (pw : PaleyWienerTestFunction) (z : ℂ) :
    loopMellinFourierTransform pw.reflect.f z =
      loopMellinFourierTransform pw.f (-z) := by
  unfold loopMellinFourierTransform PaleyWienerTestFunction.reflect
  dsimp only
  rw [← MeasureTheory.integral_neg_eq_self]
  congr 1
  ext u
  simp [mul_neg, neg_mul]

/-- **Unconditional Full-Line Two-Sided Prime-Orbit Evaluation from Right & Reflected Vertical Lines:**
Summing the Module 117 right-vertical Fourier inversion for `pw` and `pw.reflect` produces
the exact two-sided von Mangoldt prime-orbit series `-∑' n, (Λ(n)/√n) (f(log n) + f(-log n))`! -/
theorem twoSided_vertical_primeOrbit_sum_eq
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * ∫ y : ℝ,
          weilZetaContourIntegrand pw.reflect (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      -∑' n : ℕ,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ))) := by
  rw [rightVertical_fullLine_integral_eq_neg_primeOrbit_half pw hσ₀,
      rightVertical_fullLine_integral_eq_neg_primeOrbit_half pw.reflect hσ₀]
  have hsumm_pw : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        pw.f (Real.log (n : ℝ))) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (Real.exp pw.A) + 1)) ?_
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0]
      have hgt : Real.exp pw.A < (n : ℝ) := by
        have h1 : Real.exp pw.A < ((Nat.floor (Real.exp pw.A) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((Nat.floor (Real.exp pw.A) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hlog : pw.A < Real.log (n : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos pw.A) hgt
        rwa [Real.log_exp] at this
      have h0 : pw.f (Real.log (n : ℝ)) = 0 :=
        pw.support_subset _ (by rw [abs_of_pos (lt_trans pw.hA hlog)]; exact hlog)
      rw [h0, mul_zero]
  have hsumm_refl : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        pw.reflect.f (Real.log (n : ℝ))) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (Real.exp pw.A) + 1)) ?_
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0]
      have hgt : Real.exp pw.A < (n : ℝ) := by
        have h1 : Real.exp pw.A < ((Nat.floor (Real.exp pw.A) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((Nat.floor (Real.exp pw.A) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hlog : pw.A < Real.log (n : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos pw.A) hgt
        rwa [Real.log_exp] at this
      have h0 : pw.reflect.f (Real.log (n : ℝ)) = 0 :=
        pw.reflect.support_subset _ (by
          change pw.A < |Real.log (n : ℝ)|
          rw [abs_of_pos (lt_trans pw.hA hlog)]; exact hlog)
      rw [h0, mul_zero]
  rw [← neg_add, ← hsumm_pw.tsum_add hsumm_refl]
  congr 1
  congr 1
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
    change _ * pw.f (Real.log (n : ℝ)) + _ * pw.f (-Real.log (n : ℝ)) = _
    ring

/-- **Asymptotic Convergence (`T → +∞`) of the Two-Sided Vertical Prime-Orbit Integral:** -/
theorem tendsto_twoSided_primeOrbit_vertical_sum
    (pw : PaleyWienerTestFunction) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Tendsto
      (fun T : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            weilZetaContourIntegrand pw (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T,
            weilZetaContourIntegrand pw.reflect (((1 / 2 + σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (-∑' n : ℕ,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ))))) := by
  have h1 := tendsto_rightVertical_integral_neg_primeOrbit_half pw hσ₀
  have h2 := tendsto_rightVertical_integral_neg_primeOrbit_half pw.reflect hσ₀
  have hadd := h1.add h2
  have hlim :
      (-∑' n : ℕ, if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          pw.f (Real.log (n : ℝ))) +
      (-∑' n : ℕ, if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          pw.reflect.f (Real.log (n : ℝ))) =
      -∑' n : ℕ, if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (pw.f (Real.log (n : ℝ)) + pw.f (-Real.log (n : ℝ))) := by
    rw [← rightVertical_fullLine_integral_eq_neg_primeOrbit_half pw hσ₀,
        ← rightVertical_fullLine_integral_eq_neg_primeOrbit_half pw.reflect hσ₀]
    exact twoSided_vertical_primeOrbit_sum_eq pw hσ₀
  rwa [hlim] at hadd

end GeometricSingularityLoop
