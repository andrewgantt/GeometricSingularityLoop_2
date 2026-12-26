module

public import GeometricSingularityLoop.UnconditionalZeroDensityAndAbsoluteConvergence

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Countability of `CriticalStripZero`:**
Every critical-strip zero belongs to `unitBandZeros ⌊|ρ.im|⌋₊`, giving an explicit injection
into the countable sigma type `Σ n : ℕ, ↥(unitBandZeros n)`. -/
theorem countable_criticalStripZero : Countable CriticalStripZero := by
  let f : CriticalStripZero → Σ n : ℕ, ↥(unitBandZeros n) := fun ρ =>
    ⟨Nat.floor |ρ.val.im|, ⟨ρ.val, (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩⟩⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun x : Σ n : ℕ, ↥(unitBandZeros n) => (x.2 : ℂ)) h)
  exact hf.countable

/-- **Translation-Correlation Paley–Wiener Test Function (`(f_t * f̃)(u)`):** -/
noncomputable def PaleyWienerTestFunction.shiftCorr
    (pw : PaleyWienerTestFunction) (t : ℝ) : PaleyWienerTestFunction :=
  (pw.shift t).convolve pw.involution

/-- **Exact Fourier–Mellin Transform of `pw.shiftCorr t`:**
`(f_t * f̃)^(z) = exp(i z t) * (f * f̃)^(z)`. -/
theorem loopMellinFourierTransform_shiftCorr
    (pw : PaleyWienerTestFunction) (t : ℝ) (z : ℂ) :
    loopMellinFourierTransform (pw.shiftCorr t).f z =
      Complex.exp (Complex.I * z * (t : ℂ)) *
        loopMellinFourierTransform pw.selfConvolveUnconditional.f z := by
  change loopMellinFourierTransform (weilConvolution (pw.shift t).f pw.involution.f) z = _
  rw [loopMellinFourierTransform_weilConvolution_mul (pw.shift t) pw.involution z,
      loopMellinFourierTransform_shift pw t z]
  change Complex.exp (Complex.I * z * (t : ℂ)) * loopMellinFourierTransform pw.f z *
      loopMellinFourierTransform pw.involution.f z =
    Complex.exp (Complex.I * z * (t : ℂ)) *
      loopMellinFourierTransform (weilSelfConvolution pw.f) z
  rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul pw z]
  dsimp only [PaleyWienerTestFunction.involution]
  ring

/-- **Critical-Strip Coordinate Identity (`i * criticalStripToSpectral ρ * t = (ρ - 1/2) * t`):** -/
theorem I_mul_criticalStripToSpectral_mul (ρ : ℂ) (t : ℝ) :
    Complex.I * criticalStripToSpectral ρ * (t : ℂ) = (ρ - (1 / 2 : ℂ)) * (t : ℂ) := by
  unfold criticalStripToSpectral
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- **Spectral Coefficient `a_ρ(f) := ord_ρ(ζ) * (f * f̃)^((ρ - 1/2)/i)`:** -/
noncomputable def weilSpectralCoeff
    (pw : PaleyWienerTestFunction) (ρ : CriticalStripZero) : ℂ :=
  (zetaZeroOrder ρ.val : ℂ) *
    loopMellinFourierTransform pw.selfConvolveUnconditional.f (criticalStripToSpectral ρ.val)

/-- **Absolute Summability of the Spectral Coefficients `weilSpectralCoeff pw`:** -/
theorem summable_weilSpectralCoeff (pw : PaleyWienerTestFunction) :
    Summable (weilSpectralCoeff pw) :=
  summable_criticalStripZero_paleyWiener pw.selfConvolveUnconditional

/-- **Absolute Summability of `‖weilSpectralCoeff pw ρ‖`:** -/
theorem summable_norm_weilSpectralCoeff (pw : PaleyWienerTestFunction) :
    Summable (fun ρ : CriticalStripZero => ‖weilSpectralCoeff pw ρ‖) := by
  obtain ⟨C, hC_nn, hC⟩ := pw.selfConvolveUnconditional.exists_criticalStrip_inv_sq_bound
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
    (summable_criticalStripZero_inv_one_add_sq.mul_left C)
  dsimp only [weilSpectralCoeff]
  rw [norm_mul, Complex.norm_natCast]
  calc (zetaZeroOrder ρ.val : ℝ) *
        ‖loopMellinFourierTransform pw.selfConvolveUnconditional.f (criticalStripToSpectral ρ.val)‖
      ≤ (zetaZeroOrder ρ.val : ℝ) * (C * (1 + |ρ.val.im|)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (hC ρ.val ρ.property.1 ρ.property.2.1) (Nat.cast_nonneg _)
    _ = C * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by ring

/-- **Translation Correlation Functional `Φ_f(t) := W_exact(f_t * f̃)`:** -/
noncomputable def weilTranslationCorr
    (pw : PaleyWienerTestFunction) (t : ℝ) : ℂ :=
  exactExplicitWeilFunctional (pw.shiftCorr t)

/-- **Unconditional Spectral Series Expansion of `weilTranslationCorr pw t`:** -/
theorem weilTranslationCorr_eq_tsum (pw : PaleyWienerTestFunction) (t : ℝ) :
    weilTranslationCorr pw t =
      ∑' ρ : CriticalStripZero,
        weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ)) := by
  unfold weilTranslationCorr
  rw [← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros (pw.shiftCorr t)]
  refine tsum_congr fun ρ => ?_
  rw [loopMellinFourierTransform_shiftCorr, I_mul_criticalStripToSpectral_mul]
  dsimp only [weilSpectralCoeff]
  ring

/-- **At `t = 0`, `weilTranslationCorr pw 0 = exactExplicitWeilFunctional pw.selfConvolveUnconditional`:** -/
theorem weilTranslationCorr_zero (pw : PaleyWienerTestFunction) :
    weilTranslationCorr pw 0 = exactExplicitWeilFunctional pw.selfConvolveUnconditional := by
  rw [weilTranslationCorr_eq_tsum, ← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros]
  refine tsum_congr fun ρ => ?_
  simp [weilSpectralCoeff]

/-- **Critical-Strip Involution `ρ ↦ 1 - conj ρ` on `CriticalStripZero`:** -/
noncomputable def criticalStripZeroReflect : CriticalStripZero ≃ CriticalStripZero where
  toFun ρ := ⟨1 - starRingEnd ℂ ρ.val, by
    have h0 := ρ.property.1
    have h1 := ρ.property.2.1
    have hz := ρ.property.2.2
    have hρ0 : ρ.val ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hρ1 : ρ.val ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have h1ρ0 : 1 - ρ.val ≠ 0 := sub_ne_zero.mpr hρ1.symm
    have h1ρ1 : 1 - ρ.val ≠ 1 := fun h => hρ0 (by linear_combination -h)
    have hGρ := Complex.Gammaℝ_ne_zero_of_re_pos h0
    have hc0 : completedRiemannZeta ρ.val = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hGρ
    have hz1 : riemannZeta (1 - ρ.val) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1ρ0, completedRiemannZeta_one_sub, hc0, zero_div]
    have hconj : 1 - starRingEnd ℂ ρ.val = starRingEnd ℂ (1 - ρ.val) := by
      rw [map_sub, map_one]
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    rw [hconj, riemannZeta_conj h1ρ1, hz1, map_zero]⟩
  invFun ρ := ⟨1 - starRingEnd ℂ ρ.val, by
    have h0 := ρ.property.1
    have h1 := ρ.property.2.1
    have hz := ρ.property.2.2
    have hρ0 : ρ.val ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hρ1 : ρ.val ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have h1ρ0 : 1 - ρ.val ≠ 0 := sub_ne_zero.mpr hρ1.symm
    have h1ρ1 : 1 - ρ.val ≠ 1 := fun h => hρ0 (by linear_combination -h)
    have hGρ := Complex.Gammaℝ_ne_zero_of_re_pos h0
    have hc0 : completedRiemannZeta ρ.val = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hGρ
    have hz1 : riemannZeta (1 - ρ.val) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1ρ0, completedRiemannZeta_one_sub, hc0, zero_div]
    have hconj : 1 - starRingEnd ℂ ρ.val = starRingEnd ℂ (1 - ρ.val) := by
      rw [map_sub, map_one]
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    rw [hconj, riemannZeta_conj h1ρ1, hz1, map_zero]⟩
  left_inv ρ := Subtype.ext (by simp [map_sub, map_one])
  right_inv ρ := Subtype.ext (by simp [map_sub, map_one])

/-- **Reflection-Conjugation Symmetry of `weilSpectralCoeff`:** -/
theorem weilSpectralCoeff_reflect (pw : PaleyWienerTestFunction) (ρ : CriticalStripZero) :
    weilSpectralCoeff pw (criticalStripZeroReflect ρ) =
      starRingEnd ℂ (weilSpectralCoeff pw ρ) := by
  dsimp only [weilSpectralCoeff, criticalStripZeroReflect, Equiv.coe_fn_mk]
  have hord : zetaZeroOrder (1 - starRingEnd ℂ ρ.val) = zetaZeroOrder ρ.val := by
    have hconj : 1 - starRingEnd ℂ ρ.val = starRingEnd ℂ (1 - ρ.val) := by
      rw [map_sub, map_one]
    rw [hconj, zetaZeroOrder_conj, zetaZeroOrder_one_sub ρ.property.1 ρ.property.2.1]
  rw [hord, criticalStripToSpectral_one_sub_conj]
  change ((zetaZeroOrder ρ.val : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw.f)
        (starRingEnd ℂ (criticalStripToSpectral ρ.val))) =
    starRingEnd ℂ ((zetaZeroOrder ρ.val : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw.f) (criticalStripToSpectral ρ.val))
  rw [selfConvolution_transform_conj, map_mul, map_natCast]

/-- **Hermitian Symmetry of the Translation Correlation (`Φ_f(-t) = conj (Φ_f(t))`):** -/
theorem weilTranslationCorr_neg (pw : PaleyWienerTestFunction) (t : ℝ) :
    weilTranslationCorr pw (-t) = starRingEnd ℂ (weilTranslationCorr pw t) := by
  rw [weilTranslationCorr_eq_tsum pw (-t), weilTranslationCorr_eq_tsum pw t]
  have hsum_t : Summable (fun ρ : CriticalStripZero =>
      weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ))) := by
    have h := summable_criticalStripZero_paleyWiener (pw.shiftCorr t)
    refine h.congr fun ρ => ?_
    rw [loopMellinFourierTransform_shiftCorr, I_mul_criticalStripToSpectral_mul]
    dsimp only [weilSpectralCoeff]; ring
  have hconj_tsum :
      starRingEnd ℂ (∑' ρ : CriticalStripZero,
        weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ))) =
      ∑' ρ : CriticalStripZero,
        starRingEnd ℂ (weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ))) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hsum_t.hasSum).tsum_eq.symm
  rw [hconj_tsum, ← Equiv.tsum_eq criticalStripZeroReflect]
  refine tsum_congr fun ρ => ?_
  rw [weilSpectralCoeff_reflect, map_mul, ← Complex.exp_conj]
  congr 2
  dsimp only [criticalStripZeroReflect, Equiv.coe_fn_mk]
  push_cast
  rw [map_mul, map_sub, Complex.conj_ofReal]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hhalf]
  ring

/-- **Real-Valuedness of `weilTranslationCorr pw 0`:** -/
theorem weilTranslationCorr_zero_im (pw : PaleyWienerTestFunction) :
    (weilTranslationCorr pw 0).im = 0 := by
  have h := weilTranslationCorr_neg pw 0
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **Exact Sesquilinear Expansion for `g = (pw.shift t).add (pw.smul c)`:** -/
theorem exactExplicitWeilFunctional_shift_add_smul_selfConvolution
    (pw : PaleyWienerTestFunction) (t : ℝ) (c : ℂ) :
    exactExplicitWeilFunctional ((pw.shift t).add (pw.smul c)).selfConvolveUnconditional =
      ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) * weilTranslationCorr pw 0 +
      starRingEnd ℂ c * weilTranslationCorr pw t +
      c * weilTranslationCorr pw (-t) := by
  let g := (pw.shift t).add (pw.smul c)
  have htr : ∀ z : ℂ,
      loopMellinFourierTransform g.selfConvolveUnconditional.f z =
        ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) * loopMellinFourierTransform pw.selfConvolveUnconditional.f z +
        starRingEnd ℂ c * loopMellinFourierTransform (pw.shiftCorr t).f z +
        c * loopMellinFourierTransform (pw.shiftCorr (-t)).f z := fun z => by
    change loopMellinFourierTransform (weilSelfConvolution g.f) z = _
    rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul g z,
        g.transform_involution_conj z,
        loopMellinFourierTransform_shiftCorr pw t z,
        loopMellinFourierTransform_shiftCorr pw (-t) z]
    change loopMellinFourierTransform ((pw.shift t).add (pw.smul c)).f z *
        starRingEnd ℂ (loopMellinFourierTransform ((pw.shift t).add (pw.smul c)).f (starRingEnd ℂ z)) = _
    rw [loopMellinFourierTransform_add, loopMellinFourierTransform_smul,
        loopMellinFourierTransform_shift,
        loopMellinFourierTransform_add, loopMellinFourierTransform_smul,
        loopMellinFourierTransform_shift,
        map_add, map_mul, map_mul]
    have hexp_conj :
        starRingEnd ℂ (Complex.exp (Complex.I * starRingEnd ℂ z * (t : ℂ))) =
          Complex.exp (-Complex.I * z * (t : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hexp_neg :
        Complex.exp (Complex.I * z * ((-t : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * z * (t : ℂ)) := by
      congr 1; push_cast; ring
    have hexp_one :
        Complex.exp (Complex.I * z * (t : ℂ)) * Complex.exp (-Complex.I * z * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hnorm_c : c * starRingEnd ℂ c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hself_z :
        loopMellinFourierTransform pw.selfConvolveUnconditional.f z =
          loopMellinFourierTransform pw.f z *
            starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)) := by
      change loopMellinFourierTransform (weilSelfConvolution pw.f) z = _
      rw [loopMellinFourierTransform_weilSelfConvolution_eq_mul pw z, pw.transform_involution_conj z]
    rw [hexp_conj, hexp_neg, hself_z]
    push_cast
    rw [← hnorm_c]
    calc (Complex.exp (Complex.I * z * (t : ℂ)) * loopMellinFourierTransform pw.f z +
            c * loopMellinFourierTransform pw.f z) *
          (Complex.exp (-Complex.I * z * (t : ℂ)) *
              starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)) +
            starRingEnd ℂ c * starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)))
        = (Complex.exp (Complex.I * z * (t : ℂ)) * Complex.exp (-Complex.I * z * (t : ℂ)) +
            c * starRingEnd ℂ c) *
            (loopMellinFourierTransform pw.f z *
              starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z))) +
          starRingEnd ℂ c * (Complex.exp (Complex.I * z * (t : ℂ)) *
            (loopMellinFourierTransform pw.f z *
              starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)))) +
          c * (Complex.exp (-Complex.I * z * (t : ℂ)) *
            (loopMellinFourierTransform pw.f z *
              starRingEnd ℂ (loopMellinFourierTransform pw.f (starRingEnd ℂ z)))) := by ring
      _ = _ := by rw [hexp_one]
  rw [← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros g.selfConvolveUnconditional,
      weilTranslationCorr_zero,
      ← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros pw.selfConvolveUnconditional,
      weilTranslationCorr, weilTranslationCorr,
      ← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros (pw.shiftCorr t),
      ← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros (pw.shiftCorr (-t))]
  have hs0 := summable_criticalStripZero_paleyWiener pw.selfConvolveUnconditional
  have hs1 := summable_criticalStripZero_paleyWiener (pw.shiftCorr t)
  have hs2 := summable_criticalStripZero_paleyWiener (pw.shiftCorr (-t))
  have h1 := (hs0.mul_left ((1 + ‖c‖ ^ 2 : ℝ) : ℂ)).add (hs1.mul_left (starRingEnd ℂ c))
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs0.mul_left _).tsum_add (hs1.mul_left _),
      ← h1.tsum_add (hs2.mul_left _)]
  refine tsum_congr fun ρ => ?_
  rw [htr (criticalStripToSpectral ρ.val)]
  ring

/-- **POSITIVE-DEFINITE GLOBAL BOUNDEDNESS FROM WEIL POSITIVITY (`‖Φ_f(t)‖ ≤ Re(Φ_f(0))`):**
Assuming `ExactPaleyWienerWeilPositivity`, the translation correlation `Φ_f(t) = W_exact(f_t * f̃)`
is globally bounded on `ℝ` by `Re(Φ_f(0)) ≥ 0`! -/
theorem norm_weilTranslationCorr_le_of_weilPositivity
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (pw : PaleyWienerTestFunction) (t : ℝ) :
    ‖weilTranslationCorr pw t‖ ≤ (weilTranslationCorr pw 0).re := by
  have h0_nn : 0 ≤ (weilTranslationCorr pw 0).re := by
    rw [weilTranslationCorr_zero]; exact hWeilPos pw
  by_cases hzt : weilTranslationCorr pw t = 0
  · rw [hzt, norm_zero]; exact h0_nn
  · have hnorm_pos : 0 < ‖weilTranslationCorr pw t‖ := norm_pos_iff.mpr hzt
    let c : ℂ := -weilTranslationCorr pw t / (‖weilTranslationCorr pw t‖ : ℂ)
    have hnorm_c : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          div_self hnorm_pos.ne']
    have hpos := hWeilPos ((pw.shift t).add (pw.smul c))
    rw [exactExplicitWeilFunctional_shift_add_smul_selfConvolution,
        weilTranslationCorr_neg pw t, hnorm_c] at hpos
    have hterm_conj :
        (c * starRingEnd ℂ (weilTranslationCorr pw t)).re =
          (starRingEnd ℂ c * weilTranslationCorr pw t).re := by
      have h := Complex.conj_re (starRingEnd ℂ c * weilTranslationCorr pw t)
      rw [map_mul, Complex.conj_conj] at h
      exact h
    have hprod : starRingEnd ℂ c * weilTranslationCorr pw t =
        ((-‖weilTranslationCorr pw t‖ : ℝ) : ℂ) := by
      dsimp only [c]
      rw [map_div₀, map_neg, Complex.conj_ofReal, div_mul_eq_mul_div, neg_mul,
          Complex.conj_mul', sq, neg_div,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      push_cast; ring
    have h0_re : (((1 + 1 ^ 2 : ℝ) : ℂ) * weilTranslationCorr pw 0).re =
        2 * (weilTranslationCorr pw 0).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp only [Complex.add_re] at hpos
    rw [h0_re, hterm_conj, hprod, Complex.ofReal_re] at hpos
    linarith

/-- **Global Continuity of `t ↦ weilTranslationCorr pw t` on `ℝ`:** -/
theorem continuous_weilTranslationCorr (pw : PaleyWienerTestFunction) :
    Continuous (weilTranslationCorr pw) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have htsum_eq : weilTranslationCorr pw =
      fun t : ℝ => ∑' ρ : CriticalStripZero,
        weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ)) := by
    ext t; exact weilTranslationCorr_eq_tsum pw t
  rw [htsum_eq]
  have hcont_on : ContinuousOn
      (fun t : ℝ => ∑' ρ : CriticalStripZero,
        weilSpectralCoeff pw ρ * Complex.exp ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ)))
      (Icc (t₀ - 1) (t₀ + 1)) := by
    refine continuousOn_tsum (u := fun ρ : CriticalStripZero =>
        Real.exp (R / 2) * ‖weilSpectralCoeff pw ρ‖) ?_
      ((summable_norm_weilSpectralCoeff pw).mul_left (Real.exp (R / 2))) ?_
    · intro ρ
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    · intro ρ t ht
      rw [norm_mul, Complex.norm_exp]
      have hre_eq : ((ρ.val - (1 / 2 : ℂ)) * (t : ℂ)).re = (ρ.val.re - 1 / 2) * t := by
        simp [Complex.mul_re, Complex.sub_re]
      rw [hre_eq]
      have ht_abs : |t| ≤ R := by
        have h1 : t₀ - 1 ≤ t := ht.1
        have h2 : t ≤ t₀ + 1 := ht.2
        have h3 := neg_abs_le t₀
        have h4 := le_abs_self t₀
        dsimp [R]
        rw [abs_le]; constructor <;> linarith
      have hstrip : |ρ.val.re - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [ρ.property.1, ρ.property.2.1]
      have hexp_le : (ρ.val.re - 1 / 2) * t ≤ R / 2 := by
        calc (ρ.val.re - 1 / 2) * t ≤ |(ρ.val.re - 1 / 2) * t| := le_abs_self _
          _ = |ρ.val.re - 1 / 2| * |t| := abs_mul _ _
          _ ≤ (1 / 2) * R := mul_le_mul hstrip ht_abs (abs_nonneg _) (by norm_num)
          _ = R / 2 := by ring
      calc ‖weilSpectralCoeff pw ρ‖ * Real.exp ((ρ.val.re - 1 / 2) * t)
          ≤ ‖weilSpectralCoeff pw ρ‖ * Real.exp (R / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (norm_nonneg _)
        _ = Real.exp (R / 2) * ‖weilSpectralCoeff pw ρ‖ := mul_comm _ _
  exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **Laplace Transform of the Translation Correlation (`L_f(w) := ∫₀^∞ Φ_f(t) e^{-w t} dt`):** -/
noncomputable def weilCorrLaplace (pw : PaleyWienerTestFunction) (w : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi (0 : ℝ), weilTranslationCorr pw t * Complex.exp (-w * (t : ℂ))

/-- **Elementary Exponential Integrability Helper: `t ↦ C * t * exp (-δ * t)` is Integrable on `(0, ∞)`:** -/
theorem integrableOn_mul_exp_neg_Ioi {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => C * t * Real.exp (-δ * t)) (Ioi (0 : ℝ)) volume := by
  have hbase : IntegrableOn (fun t : ℝ => (C * (2 / δ)) * Real.exp (-(δ / 2) * t))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (a := -(δ / 2)) (by linarith) 0).const_mul (C * (2 / δ))
  refine hbase.mono' ((continuous_const.mul continuous_id |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hlin : (δ / 2) * t ≤ Real.exp ((δ / 2) * t) :=
    le_trans (by linarith) (Real.add_one_le_exp ((δ / 2) * t))
  have ht_le : t ≤ (2 / δ) * Real.exp ((δ / 2) * t) := by
    have hmul := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 2 / δ by positivity)
    have hcancel : (2 / δ) * ((δ / 2) * t) = t := by field_simp [hδ.ne']
    linarith
  calc C * t * Real.exp (-δ * t)
      ≤ C * ((2 / δ) * Real.exp ((δ / 2) * t)) * Real.exp (-δ * t) := by gcongr
    _ = (C * (2 / δ)) * (Real.exp ((δ / 2) * t) * Real.exp (-δ * t)) := by ring
    _ = (C * (2 / δ)) * Real.exp (-(δ / 2) * t) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Holomorphicity of `weilCorrLaplace pw` on `{w : ℂ | 0 < w.re}` Given Global Boundedness:** -/
theorem differentiableOn_weilCorrLaplace_of_bounded
    (pw : PaleyWienerTestFunction) {M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖weilTranslationCorr pw t‖ ≤ M) :
    DifferentiableOn ℂ (weilCorrLaplace pw) {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  have hw₀_pos : 0 < w₀.re := hw₀
  let δ : ℝ := w₀.re / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let F : ℂ → ℝ → ℂ := fun w t => weilTranslationCorr pw t * Complex.exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t => -(t : ℂ) * weilTranslationCorr pw t * Complex.exp (-w * (t : ℂ))
  let bound : ℝ → ℝ := fun t => M * t * Real.exp (-δ * t)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun w =>
      ((continuous_weilTranslationCorr pw).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-w₀.re * t)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -w₀.re) (by linarith) 0).const_mul M
    refine hdom.mono' (((continuous_weilTranslationCorr pw).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-w₀ * (t : ℂ)).re = -w₀.re * t := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hbound t (le_of_lt ht)) (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi (0 : ℝ))) :=
    (((Complex.continuous_ofReal.neg).mul (continuous_weilTranslationCorr pw)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ, ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht_pos : 0 < t := ht
    have hw_dist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_re_ge : δ ≤ w.re := by
      have habs : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      have hlo := (abs_le.mp (le_trans habs hw_dist.le)).1
      dsimp [δ] at hlo ⊢; linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        Complex.norm_exp]
    have hre : (-w * (t : ℂ)).re = -w.re * t := by simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (-w.re * t) ≤ Real.exp (-δ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc t * ‖weilTranslationCorr pw t‖ * Real.exp (-w.re * t)
        ≤ t * M * Real.exp (-δ * t) := by
          have h1 : t * ‖weilTranslationCorr pw t‖ ≤ t * M :=
            mul_le_mul_of_nonneg_left (hbound t ht_pos.le) ht_pos.le
          exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ = M * t * Real.exp (-δ * t) := by ring
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_mul_exp_neg_Ioi hM_nn hδ_pos
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (fun u => F u t) (F' w t) w := by
    refine Filter.Eventually.of_forall fun t w _ => ?_
    have hlin : HasDerivAt (fun u : ℂ => -u * (t : ℂ)) (-(t : ℂ)) w := by
      have h1 := (hasDerivAt_id w).neg.mul_const (t : ℂ)
      simpa using h1
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (weilTranslationCorr pw t)
    convert hmul using 1
    dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hδ_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt.differentiableWithinAt

/-- **Holomorphicity of `weilCorrLaplace pw` on `{w : ℂ | 0 < w.re}` Under Weil Positivity:** -/
theorem differentiableOn_weilCorrLaplace
    (hWeilPos : ExactPaleyWienerWeilPositivity) (pw : PaleyWienerTestFunction) :
    DifferentiableOn ℂ (weilCorrLaplace pw) {w : ℂ | 0 < w.re} := by
  have h0_nn : 0 ≤ (weilTranslationCorr pw 0).re := by
    rw [weilTranslationCorr_zero]; exact hWeilPos pw
  exact differentiableOn_weilCorrLaplace_of_bounded pw h0_nn
    (fun t _ => norm_weilTranslationCorr_le_of_weilPositivity hWeilPos pw t)

/-- **Elementary Complex Exponential Laplace Integral (`∫₀^∞ exp(z t) dt = -1 / z` for `Re(z) < 0`):** -/
theorem integral_cexp_mul_Ioi_of_re_neg {z : ℂ} (hz : z.re < 0) :
    (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ))) = -1 / z := by
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  let F : ℝ → ℂ := fun t => Complex.exp (z * (t : ℂ)) / z
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (z * (t : ℂ))) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => z * (u : ℂ)) z t := by
      have := Complex.ofRealCLM.hasDerivAt (x := t)
      simpa using this.const_mul z
    have h2 := h1.cexp.div_const z
    have heq : Complex.exp (z * (t : ℂ)) * z / z = Complex.exp (z * (t : ℂ)) :=
      mul_div_cancel_right₀ _ hz_ne
    simpa [F, heq] using h2
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun t : ℝ => ‖F t‖) = fun t => Real.exp (z.re * t) / ‖z‖ := by
      ext t
      dsimp only [F]
      rw [norm_div, Complex.norm_exp]
      congr 2; simp [Complex.mul_re]
    rw [hnorm_eq]
    have hneg : Tendsto (fun t : ℝ => z.re * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hz tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (z.re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.div_const ‖z‖
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (z * (t : ℂ))) (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (z.re * t)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi hz 0
    refine hdom.mono' (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    have hre : (z * (t : ℂ)).re = z.re * t := by simp [Complex.mul_re]
    rw [hre]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = 1 / z := by simp [F]
  rw [hftc, hF0]
  ring

/-- **Spectral Resolvent Series `R_f(w) := ∑' ρ : CriticalStripZero, a_ρ(f) / (w - (ρ - 1/2))`:** -/
noncomputable def weilSpectralResolvent (pw : PaleyWienerTestFunction) (w : ℂ) : ℂ :=
  ∑' ρ : CriticalStripZero, weilSpectralCoeff pw ρ / (w - (ρ.val - (1 / 2 : ℂ)))

/-- **100% UNCONDITIONAL LAPLACE–SPECTRAL RESOLVENT IDENTITY ON `{w : ℂ | 1 < w.re}`:**
For EVERY `pw : PaleyWienerTestFunction` and EVERY `w : ℂ` with `1 < w.re` (with ZERO extra
hypotheses),
`weilCorrLaplace pw w = weilSpectralResolvent pw w`. -/
theorem weilCorrLaplace_eq_weilSpectralResolvent
    (pw : PaleyWienerTestFunction) {w : ℂ} (hw : 1 < w.re) :
    weilCorrLaplace pw w = weilSpectralResolvent pw w := by
  have : Countable CriticalStripZero := countable_criticalStripZero
  let G : CriticalStripZero → ℝ → ℂ := fun ρ t =>
    weilSpectralCoeff pw ρ * Complex.exp (((ρ.val - (1 / 2 : ℂ)) - w) * (t : ℂ))
  have hpoint : ∀ t : ℝ,
      weilTranslationCorr pw t * Complex.exp (-w * (t : ℂ)) = ∑' ρ : CriticalStripZero, G ρ t := by
    intro t
    rw [weilTranslationCorr_eq_tsum pw t, ← tsum_mul_right]
    refine tsum_congr fun ρ => ?_
    dsimp only [G]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hre_neg : ∀ ρ : CriticalStripZero, ((ρ.val - (1 / 2 : ℂ)) - w).re ≤ -(1 / 2 : ℝ) := by
    intro ρ
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith [ρ.property.2.1]
  have hG_int : ∀ ρ : CriticalStripZero, Integrable (G ρ) (volume.restrict (Ioi (0 : ℝ))) := fun ρ => by
    have hdom : IntegrableOn (fun t : ℝ => ‖weilSpectralCoeff pw ρ‖ * Real.exp (-(1 / 2 : ℝ) * t))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul _
    refine hdom.mono' ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp]
    have hre : (((ρ.val - (1 / 2 : ℂ)) - w) * (t : ℂ)).re = ((ρ.val - (1 / 2 : ℂ)) - w).re * t := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (((ρ.val - (1 / 2 : ℂ)) - w).re * t) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hre_neg ρ) (le_of_lt ht))
    exact mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
  have hG_norm_le : ∀ ρ : CriticalStripZero,
      (∫ t : ℝ in Ioi (0 : ℝ), ‖G ρ t‖) ≤ 2 * ‖weilSpectralCoeff pw ρ‖ := fun ρ => by
    have hint_dom : IntegrableOn (fun t : ℝ => ‖weilSpectralCoeff pw ρ‖ * Real.exp (-(1 / 2 : ℝ) * t))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul _
    have hle : (∫ t : ℝ in Ioi (0 : ℝ), ‖G ρ t‖) ≤
        ∫ t : ℝ in Ioi (0 : ℝ), ‖weilSpectralCoeff pw ρ‖ * Real.exp (-(1 / 2 : ℝ) * t) := by
      refine MeasureTheory.integral_mono_ae (hG_int ρ).norm hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp]
      have hre : (((ρ.val - (1 / 2 : ℂ)) - w) * (t : ℂ)).re = ((ρ.val - (1 / 2 : ℂ)) - w).re * t := by
        simp [Complex.mul_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hre_neg ρ) (le_of_lt ht))) (norm_nonneg _)
    have heval : (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t)) = 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
      norm_num
    rw [MeasureTheory.integral_const_mul, heval] at hle
    linarith
  have hG_sum : Summable (fun ρ : CriticalStripZero => ∫ t : ℝ in Ioi (0 : ℝ), ‖G ρ t‖) :=
    ((summable_norm_weilSpectralCoeff pw).mul_left 2).of_nonneg_of_le
      (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hG_norm_le
  have hswap := (MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum).tsum_eq.symm
  unfold weilCorrLaplace weilSpectralResolvent
  have heq_int : (∫ t : ℝ in Ioi (0 : ℝ), weilTranslationCorr pw t * Complex.exp (-w * (t : ℂ))) =
      ∫ t : ℝ in Ioi (0 : ℝ), ∑' ρ : CriticalStripZero, G ρ t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => hpoint t
  rw [heq_int, hswap]
  refine tsum_congr fun ρ => ?_
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul,
      integral_cexp_mul_Ioi_of_re_neg (lt_of_le_of_lt (hre_neg ρ) (by norm_num))]
  have hden : (ρ.val - (1 / 2 : ℂ)) - w = -(w - (ρ.val - (1 / 2 : ℂ))) := by ring
  rw [hden, div_neg, neg_div, neg_neg, mul_one_div]

end GeometricSingularityLoop
