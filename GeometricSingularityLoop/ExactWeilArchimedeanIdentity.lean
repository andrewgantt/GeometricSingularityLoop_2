module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.MeanValue
public import GeometricSingularityLoop.DigammaCriticalLineIntegrability

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Exact Guinand–Weil Archimedean Real-Space Integrand:**
For `u ≠ 0`, equals `(f(u) * exp(-|u|/2) - f(0) * exp(-2|u|)) / (1 - exp(-2|u|))`;
assigned `0` at the single measure-zero point `u = 0`. -/
noncomputable def exactArchimedeanIntegrand (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  if u = 0 then 0
  else
    (f u * (Real.exp (-(|u| / 2)) : ℂ) - f 0 * (Real.exp (-(2 * |u|)) : ℂ)) /
      ((1 - Real.exp (-(2 * |u|)) : ℝ) : ℂ)

/-- **Exact Guinand–Weil Archimedean Density Functional (`W_∞^exact(f)`):**
`-(f 0) * (log π + γ) - ∫_ℝ (f(u) * exp(-|u|/2) - f(0) * exp(-2|u|)) / (1 - exp(-2|u|)) du`.
This is the true real-space counterpart of `(2π)⁻¹ ∫_ℝ (-log π + Re ψ(1/4 + i y / 2)) f̂_ref(y) dy`. -/
noncomputable def exactArchimedeanDensityIntegral (f : ℝ → ℂ) : ℂ :=
  -(f 0) * ((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) -
    ∫ u : ℝ, exactArchimedeanIntegrand f u

/-- **Integrability of `u ↦ Real.exp (-α * |u|)` on `ℝ` for `0 < α`:** -/
theorem integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun u : ℝ => Real.exp (-α * |u|)) volume := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hα 0).congr_fun (fun u hu => ?_) measurableSet_Iic
    have hu0 : u ≤ 0 := hu
    rw [abs_of_nonpos hu0]
    ring_nf
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-α * |u|)) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).congr_fun
      (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    rw [abs_of_pos hu0]
  have hcomb := h1.union h2
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [hunion, integrableOn_univ] at hcomb
  exact hcomb

/-- **Exact Integral `∫ u : ℝ, Real.exp (-α * |u|) = 2 / α` for `0 < α`:** -/
theorem integral_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    (∫ u : ℝ, Real.exp (-α * |u|)) = 2 / α := by
  have hint := integrable_exp_neg_mul_abs hα
  have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
  rw [← hsplit]
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi 0 := compl_Iic
  rw [hcompl]
  have h1 : (∫ u : ℝ in Iic 0, Real.exp (-α * |u|)) = 1 / α := by
    have heq : EqOn (fun u : ℝ => Real.exp (-α * |u|)) (fun u : ℝ => Real.exp (α * u)) (Iic 0) := by
      intro u hu
      dsimp only
      have hu0 : u ≤ 0 := hu
      rw [abs_of_nonpos hu0]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_Iic hα 0]
    simp [one_div]
  have h2 : (∫ u : ℝ in Ioi 0, Real.exp (-α * |u|)) = 1 / α := by
    have heq : EqOn (fun u : ℝ => Real.exp (-α * |u|)) (fun u : ℝ => Real.exp ((-α) * u)) (Ioi 0) := by
      intro u hu
      dsimp only
      have hu0 : 0 < u := hu
      rw [abs_of_pos hu0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (a := -α) (by linarith) 0]
    simp [one_div]
  rw [h1, h2]
  ring

/-- **Exact Bilateral Exponential Fourier Transform (`∫_ℝ exp(-α|u|) exp(-i y u) du = 2α/(α² + y²)`):** -/
theorem integral_exp_neg_mul_abs_fourier {α : ℝ} (hα : 0 < α) (y : ℝ) :
    (∫ u : ℝ, (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) =
      ((2 * α / (α ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have hint : Integrable
      (fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))
      volume := by
    have hcont : Continuous
        (fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine Integrable.mono' (integrable_exp_neg_mul_abs hα) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))‖ = 1 := by
      have heq : -Complex.I * (y : ℂ) * (u : ℂ) = (((-(y * u) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]
  have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
  rw [← hsplit, compl_Iic]
  let a₁ : ℂ := (α : ℂ) - (y : ℂ) * Complex.I
  let a₂ : ℂ := -(α : ℂ) - (y : ℂ) * Complex.I
  have ha₁ : 0 < a₁.re := by simp [a₁, hα]
  have ha₂ : a₂.re < 0 := by simp [a₂, hα]
  have h1 :
      (∫ u : ℝ in Iic 0,
        (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) = a₁⁻¹ := by
    have heq : EqOn
        (fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))
        (fun u : ℝ => Complex.exp (a₁ * (u : ℂ))) (Iic 0) := by
      intro u hu
      dsimp only
      have hu0 : u ≤ 0 := hu
      rw [abs_of_nonpos hu0, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [a₁]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_complex_Iic ha₁ 0]
    simp [one_div]
  have h2 :
      (∫ u : ℝ in Ioi 0,
        (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) = (-a₂)⁻¹ := by
    have heq : EqOn
        (fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))
        (fun u : ℝ => Complex.exp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      have hu0 : 0 < u := hu
      rw [abs_of_pos hu0, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [a₂]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_complex_Ioi ha₂ 0]
    simp [div_eq_mul_inv, inv_neg]
  rw [h1, h2]
  have ha₁_ne : a₁ ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp [a₁] at this; linarith
  have hna₂_ne : -a₂ ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp [a₂] at this; linarith
  have hprod : a₁ * (-a₂) = (α : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    dsimp [a₁, a₂]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((y : ℂ) ^ 2) * hI2
  have hsum : a₁ + (-a₂) = 2 * (α : ℂ) := by
    dsimp [a₁, a₂]; ring
  have h12 : a₁⁻¹ + (-a₂)⁻¹ = (a₁ + (-a₂)) / (a₁ * (-a₂)) :=
    inv_add_inv ha₁_ne hna₂_ne
  rw [h12, hsum, hprod]
  push_cast
  rfl

/-- **Unconditional Lorentzian–Plancherel Identity for Every `PaleyWienerTestFunction`:**
`(2π)⁻¹ ∫_ℝ (2α / (α² + y²)) * f̂_ref(y) dy = ∫_ℝ exp(-α|u|) * f(u) du`. -/
theorem lorentzian_plancherel_identity
    (pw : PaleyWienerTestFunction) {α : ℝ} (hα : 0 < α) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, ((2 * α / (α ^ 2 + y ^ 2) : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) =
      ∫ u : ℝ, (Real.exp (-α * |u|) : ℂ) * pw.f u := by
  let F : ℝ × ℝ → ℂ := fun p =>
    (Real.exp (-α * |p.2|) : ℂ) * Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) *
      loopMellinFourierTransform pw.reflect.f (p.1 : ℂ)
  have hF_int : Integrable F (volume.prod volume) := by
    have hF_cont : Continuous F := by
      dsimp only [F]
      have h1 : Continuous (fun p : ℝ × ℝ => (Real.exp (-α * |p.2|) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_snd)))
      have h2 : Continuous (fun p : ℝ × ℝ => Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      have h3 : Continuous (fun p : ℝ × ℝ => loopMellinFourierTransform pw.reflect.f (p.1 : ℂ)) :=
        ((differentiable_loopMellinFourierTransform pw.reflect).continuous.comp
          Complex.continuous_ofReal).comp continuous_fst
      exact (h1.mul h2).mul h3
    have hdom : Integrable
        (fun p : ℝ × ℝ => ‖loopMellinFourierTransform pw.reflect.f (p.1 : ℂ)‖ *
          Real.exp (-α * |p.2|)) (volume.prod volume) :=
      (pw.reflect.integrable_transform_real.norm).mul_prod (integrable_exp_neg_mul_abs hα)
    refine Integrable.mono' hdom hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
      have heq : -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = (((-(p.1 * p.2) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one, mul_comm]
  have hrew :
      (∫ y : ℝ, ((2 * α / (α ^ 2 + y ^ 2) : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
      ∫ y : ℝ, ∫ u : ℝ, F (y, u) := by
    congr 1
    ext y
    rw [← integral_exp_neg_mul_abs_fourier hα y, ← MeasureTheory.integral_mul_const]
  rw [hrew, MeasureTheory.integral_integral_swap hF_int, ← MeasureTheory.integral_const_mul]
  have hinner :
      ∀ u : ℝ,
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F (y, u) =
          (Real.exp (-α * |u|) : ℂ) * pw.reflect.f u := by
    intro u
    have hfun :
        (fun y : ℝ => F (y, u)) =
        fun y : ℝ => (Real.exp (-α * |u|) : ℂ) *
          (loopMellinFourierTransform pw.reflect.f (y : ℂ) *
            Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) := by
      ext y; dsimp only [F]; ring
    rw [hfun, MeasureTheory.integral_const_mul,
        show ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((Real.exp (-α * |u|) : ℂ) *
              ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ) *
                Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) =
          (Real.exp (-α * |u|) : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ) *
                Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) by ring,
        pw.reflect.fourier_inversion_unconditional u]
  have hfun2 :
      (fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F (y, u)) =
      fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * pw.reflect.f u := funext hinner
  rw [hfun2]
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun u : ℝ => (Real.exp (-α * |u|) : ℂ) * pw.f u) volume
  rw [← hneg]
  congr 1
  ext u
  unfold PaleyWienerTestFunction.reflect
  simp [abs_neg]

/-- **Exact Integral `∫ u : ℝ, |u| * Real.exp (-α * |u|) = 2 / α²` for `0 < α`:** -/
theorem integrable_abs_mul_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun u : ℝ => |u| * Real.exp (-α * |u|)) volume := by
  have hdom : Integrable (fun u : ℝ => (2 / α) * Real.exp (-(α / 2) * |u|)) volume :=
    (integrable_exp_neg_mul_abs (by linarith : 0 < α / 2)).const_mul (2 / α)
  have hcont : Continuous (fun u : ℝ => |u| * Real.exp (-α * |u|)) :=
    continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)]
  have hexp_ge : (α / 2) * |u| ≤ Real.exp ((α / 2) * |u|) := by
    have := Real.add_one_le_exp ((α / 2) * |u|)
    linarith
  have hmul : (α / 2) * |u| * Real.exp (-α * |u|) ≤ Real.exp (-(α / 2) * |u|) := by
    have h1 := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-α * |u|)).le
    rw [← Real.exp_add] at h1
    have harg : (α / 2) * |u| + -α * |u| = -(α / 2) * |u| := by ring
    rw [harg] at h1
    exact h1
  have h2a_pos : 0 < 2 / α := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul h2a_pos.le
  have hcancel : (2 / α) * ((α / 2) * |u| * Real.exp (-α * |u|)) = |u| * Real.exp (-α * |u|) := by
    have hne : α ≠ 0 := ne_of_gt hα
    field_simp [hne]
  linarith

/-- **Exact Value `∫ u : ℝ, |u| * Real.exp (-α * |u|) = 2 / α²` for `0 < α`:** -/
theorem integral_abs_mul_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    (∫ u : ℝ, |u| * Real.exp (-α * |u|)) = 2 / α ^ 2 := by
  have hint := integrable_abs_mul_exp_neg_mul_abs hα
  have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
  rw [← hsplit, compl_Iic]
  have hIoi : (∫ u : ℝ in Ioi 0, |u| * Real.exp (-α * |u|)) = 1 / α ^ 2 := by
    have heq : EqOn (fun u : ℝ => |u| * Real.exp (-α * |u|))
        (fun u : ℝ => u * Real.exp (-α * u)) (Ioi 0) := fun u hu => by
      dsimp only
      have hu0 : 0 < u := hu
      rw [abs_of_pos hu0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    let F : ℝ → ℝ := fun u => -(α * u + 1) / α ^ 2 * Real.exp (-α * u)
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-α * u)) u := fun u _ => by
      have hlin : HasDerivAt (fun t : ℝ => -(α * t + 1) / α ^ 2) (-α / α ^ 2) u := by
        have h1 : HasDerivAt (fun t : ℝ => α * t + 1) α u := by
          simpa using (hasDerivAt_id u |>.const_mul α).add_const (1 : ℝ)
        exact (h1.neg).div_const (α ^ 2)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-α * t)) ((-α) * Real.exp (-α * u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => (-α) * t) (-α) u := by
          simpa using (hasDerivAt_id u).const_mul (-α)
        simpa [mul_comm] using h1.exp
      have hprod := hlin.mul hexp
      convert hprod using 1
      have hne : α ≠ 0 := ne_of_gt hα
      field_simp [hne]
      ring
    have hint_Ioi : IntegrableOn (fun u : ℝ => u * Real.exp (-α * u)) (Ioi 0) volume :=
      hint.integrableOn.congr_fun heq measurableSet_Ioi
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun u : ℝ => u * Real.exp (-α * u)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using
            Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := hbase.comp (Filter.tendsto_id.const_mul_atTop hα)
        have hsc := hcomp.const_mul α⁻¹
        have hne : α ≠ 0 := ne_of_gt hα
        simpa [Function.comp_def, mul_assoc, inv_mul_cancel_left₀ hne] using hsc
      have hterm2 : Tendsto (fun u : ℝ => Real.exp (-α * u)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun u : ℝ => (-α) * u) atTop atBot :=
          tendsto_const_nhds.neg_mul_atTop (by linarith : -α < 0) tendsto_id
        exact Real.tendsto_exp_atBot.comp hneg
      have hcomb := (hterm1.const_mul (-1 / α)).add (hterm2.const_mul (-1 / α ^ 2))
      have hcomb' :
          Tendsto (fun u : ℝ => -1 / α * (u * Real.exp (-α * u)) + -1 / α ^ 2 * Real.exp (-α * u))
            atTop (𝓝 0) := by
        simpa using hcomb
      have hne : α ≠ 0 := ne_of_gt hα
      refine hcomb'.congr fun u => ?_
      dsimp only [F]
      field_simp [hne]
      ring
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi hlim
    rw [hval]
    dsimp only [F]
    simp
    ring
  have hIic : (∫ u : ℝ in Iic 0, |u| * Real.exp (-α * |u|)) = 1 / α ^ 2 := by
    have hneg := integral_comp_neg_Ioi (f := fun u : ℝ => |u| * Real.exp (-α * |u|)) (0 : ℝ)
    simp only [neg_zero] at hneg
    rw [← hneg]
    have heq : (fun u : ℝ => |-u| * Real.exp (-α * |-u|)) =
        fun u : ℝ => |u| * Real.exp (-α * |u|) := by
      ext u; rw [abs_neg]
    rw [heq, hIoi]
  rw [hIic, hIoi]
  ring

/-- **Global Lipschitz Bound for Every `PaleyWienerTestFunction` Around `u = 0`:** -/
theorem PaleyWienerTestFunction.exists_lipschitz_at_zero (pw : PaleyWienerTestFunction) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, ‖pw.f u - pw.f 0‖ ≤ L * |u| := by
  have hcont : Continuous (_root_.deriv pw.f) := pw.deriv.smooth.continuous
  have hcompact : IsCompact (Icc (-pw.A) pw.A) := isCompact_Icc
  have hne : (Icc (-pw.A) pw.A).Nonempty := ⟨0, by linarith [pw.hA], by linarith [pw.hA]⟩
  obtain ⟨u₀, _, hu₀⟩ := hcompact.exists_isMaxOn hne hcont.norm.continuousOn
  let L : ℝ := ‖_root_.deriv pw.f u₀‖
  refine ⟨L, norm_nonneg _, fun u => ?_⟩
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖_root_.deriv pw.f x‖ ≤ L := fun x _ => by
    by_cases hx : |x| ≤ pw.A
    · exact hu₀ (abs_le.mp hx)
    · have hgt : pw.A < |x| := lt_of_not_ge hx
      have h0 : _root_.deriv pw.f x = 0 := pw.deriv.support_subset x hgt
      rw [h0, norm_zero]
      exact norm_nonneg _
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ pw.f x := fun x _ =>
    pw.smooth.differentiable (by simp) x
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ 0) (mem_univ u)
  simpa [Real.norm_eq_abs] using hmvt

/-- **Elementary Exponential Difference Bound (`0 ≤ exp(-t/2) - exp(-2t) ≤ (3/2) * t * exp(-t/2)`):** -/
theorem exp_neg_half_sub_exp_neg_two_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(t / 2)) - Real.exp (-(2 * t)) ∧
      Real.exp (-(t / 2)) - Real.exp (-(2 * t)) ≤ (3 / 2 : ℝ) * t * Real.exp (-(t / 2)) := by
  have hfac : Real.exp (-(t / 2)) - Real.exp (-(2 * t)) =
      Real.exp (-(t / 2)) * (1 - Real.exp (-(3 / 2 * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  constructor
  · have hle : -(2 * t) ≤ -(t / 2) := by linarith
    have := Real.exp_le_exp.mpr hle
    linarith
  · rw [hfac]
    have h1 : 1 - Real.exp (-(3 / 2 * t)) ≤ 3 / 2 * t := by
      have := Real.add_one_le_exp (-(3 / 2 * t))
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(t / 2))).le
    linarith

/-- **Term-by-Term Identification of Each Weierstrass Lorentzian Integral With Its Real-Space Exponential Integral:** -/
theorem weierstrass_term_spectral_eq_real (pw : PaleyWienerTestFunction) (k : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ,
          ((1 / ((k : ℝ) + 1) -
            2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) =
      -∫ u : ℝ,
        (pw.f u * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ) -
          pw.f 0 * (Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) : ℂ)) := by
  let α₁ : ℝ := 2 * (k : ℝ) + 1 / 2
  let α₂ : ℝ := 2 * ((k : ℝ) + 1)
  have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₂ : 0 < α₂ := by dsimp [α₂]; positivity
  have hint_c : Integrable
      (fun y : ℝ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ)) volume :=
    pw.reflect.integrable_transform_real.const_mul _
  have hint_l : Integrable
      (fun y : ℝ => ((2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) *
        loopMellinFourierTransform pw.reflect.f (y : ℂ)) volume := by
    have hcont : Continuous
        (fun y : ℝ => ((2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ)) := by
      have hden_ne : ∀ y : ℝ, α₁ ^ 2 + y ^ 2 ≠ 0 := fun y => by nlinarith [sq_nonneg y]
      exact (Complex.continuous_ofReal.comp
        (continuous_const.div (continuous_const.add (continuous_pow 2)) hden_ne)).mul
        ((differentiable_loopMellinFourierTransform pw.reflect).continuous.comp Complex.continuous_ofReal)
    refine Integrable.mono' (pw.reflect.integrable_transform_real.norm.const_mul (2 / α₁))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * α₁ / (α₁ ^ 2 + y ^ 2))]
    have hle : 2 * α₁ / (α₁ ^ 2 + y ^ 2) ≤ 2 / α₁ := by
      have hden : 0 < α₁ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      rw [div_le_div_iff₀ hden hα₁]
      nlinarith [sq_nonneg y]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hfun_split :
      (fun y : ℝ =>
        ((1 / ((k : ℝ) + 1) - 2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
      fun y : ℝ =>
        ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * loopMellinFourierTransform pw.reflect.f (y : ℂ) -
        ((2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) * loopMellinFourierTransform pw.reflect.f (y : ℂ) := by
    ext y; rw [Complex.ofReal_sub, sub_mul]
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ,
        ((1 / ((k : ℝ) + 1) - 2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) *
          loopMellinFourierTransform pw.reflect.f (y : ℂ) = _
  rw [hfun_split, MeasureTheory.integral_sub hint_c hint_l, mul_sub]
  have hpart1 :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) =
        ∫ u : ℝ, pw.f 0 * (Real.exp (-(α₂ * |u|)) : ℂ) := by
    rw [MeasureTheory.integral_const_mul]
    have hinv0 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ) = pw.f 0 := by
      simpa [PaleyWienerTestFunction.reflect] using pw.reflect.fourier_inversion_unconditional 0
    have hlhs :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) *
              ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
          pw.f 0 * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
      calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) *
              ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ))
          = (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ y : ℝ, loopMellinFourierTransform pw.reflect.f (y : ℂ)) *
            ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by ring
        _ = pw.f 0 * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by rw [hinv0]
    rw [hlhs, MeasureTheory.integral_const_mul]
    congr 1
    have hreal_int : (∫ u : ℝ, Real.exp (-(α₂ * |u|))) = 1 / ((k : ℝ) + 1) := by
      have harg : (fun u : ℝ => Real.exp (-(α₂ * |u|))) = fun u : ℝ => Real.exp (-α₂ * |u|) := by
        ext u; congr 1; ring
      rw [harg, integral_exp_neg_mul_abs hα₂]
      dsimp [α₂]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
    rw [← hreal_int]
    exact (Complex.ofRealCLM.integral_comp_comm (by
      have harg : (fun u : ℝ => Real.exp (-(α₂ * |u|))) = fun u : ℝ => Real.exp (-α₂ * |u|) := by
        ext u; congr 1; ring
      rw [harg]; exact integrable_exp_neg_mul_abs hα₂)).symm
  have hpart2 :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ, ((2 * α₁ / (α₁ ^ 2 + y ^ 2) : ℝ) : ℂ) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ) =
        ∫ u : ℝ, pw.f u * (Real.exp (-(α₁ * |u|)) : ℂ) := by
    rw [lorentzian_plancherel_identity pw hα₁]
    congr 1
    ext u
    have harg : -α₁ * |u| = -(α₁ * |u|) := by ring
    rw [harg, mul_comm]
  rw [hpart1, hpart2]
  have hint_u1 : Integrable (fun u : ℝ => pw.f u * (Real.exp (-(α₁ * |u|)) : ℂ)) volume := by
    have hcont : Continuous (fun u : ℝ => pw.f u * (Real.exp (-(α₁ * |u|)) : ℂ)) :=
      pw.smooth.continuous.mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs |>.neg)))
    have hsupp : HasCompactSupport (fun u : ℝ => pw.f u * (Real.exp (-(α₁ * |u|)) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -pw.A) (b := pw.A))
        (fun u hu => by
          by_contra hnot
          have hgt : pw.A < |u| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h1 | h2
            · rw [abs_of_neg (by linarith [pw.hA])]; linarith
            · rw [abs_of_pos (by linarith [pw.hA])]; linarith
          exact hu (by dsimp only; rw [pw.support_subset u hgt, zero_mul]))
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_u2 : Integrable (fun u : ℝ => pw.f 0 * (Real.exp (-(α₂ * |u|)) : ℂ)) volume := by
    have heq : (fun u : ℝ => (Real.exp (-(α₂ * |u|)) : ℂ)) =
        fun u : ℝ => Complex.ofRealCLM (Real.exp (-α₂ * |u|)) := by
      ext u
      show (Real.exp (-(α₂ * |u|)) : ℂ) = (Real.exp (-α₂ * |u|) : ℂ)
      congr 2
      ring
    have hint_c2 : Integrable (fun u : ℝ => (Real.exp (-(α₂ * |u|)) : ℂ)) volume := by
      rw [heq]
      exact Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_abs hα₂)
    exact hint_c2.const_mul (pw.f 0)
  rw [MeasureTheory.integral_sub hint_u1 hint_u2]
  ring

/-- **Master Unconditional Archimedean Spectral–Real Identity (`W_∞^spec(pw) = W_∞^exact(pw.f)`):**
Proves unconditionally for EVERY `PaleyWienerTestFunction` that the full critical-line
digamma integral equals `exactArchimedeanDensityIntegral pw.f`. -/
theorem criticalLineArchimedeanFullIntegral_eq_exactArchimedeanDensityIntegral
    (pw : PaleyWienerTestFunction) :
    criticalLineArchimedeanFullIntegral pw = exactArchimedeanDensityIntegral pw.f := by
  rw [criticalLineArchimedeanFullIntegral_eq_tsum pw]
  unfold exactArchimedeanDensityIntegral
  have hrew_terms :
      (∑' k : ℕ,
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ,
            ((1 / ((k : ℝ) + 1) -
              2 * (2 * (k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) *
            loopMellinFourierTransform pw.reflect.f (y : ℂ)) =
      -(∑' k : ℕ,
        ∫ u : ℝ,
          (pw.f u * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ) -
            pw.f 0 * (Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) : ℂ))) := by
    rw [← tsum_neg]
    congr 1
    ext k
    exact weierstrass_term_spectral_eq_real pw k
  rw [hrew_terms, sub_eq_add_neg]
  congr 2
  -- Apply `hasSum_integral_of_summable_integral_norm` to swap `∑'_k` and `∫_u`
  let G : ℕ → ℝ → ℂ := fun k u =>
    pw.f u * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ) -
      pw.f 0 * (Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) : ℂ)
  obtain ⟨L, hL_nn, hL⟩ := pw.exists_lipschitz_at_zero
  let M : ℝ := L + (3 / 2 : ℝ) * ‖pw.f 0‖
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hG_bound : ∀ (k : ℕ) (u : ℝ),
      ‖G k u‖ ≤ M * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by
    intro k u
    dsimp only [G]
    have hsplit :
        pw.f u * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ) -
          pw.f 0 * (Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) : ℂ) =
        (pw.f u - pw.f 0) * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ) +
          pw.f 0 *
            (((Real.exp (-(2 * (k : ℝ) * |u|)) *
              (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|)))) : ℝ) : ℂ) := by
      have he1 : Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) =
          Real.exp (-(2 * (k : ℝ) * |u|)) * Real.exp (-(|u| / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) =
          Real.exp (-(2 * (k : ℝ) * |u|)) * Real.exp (-(2 * |u|)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2]
      push_cast
      ring
    rw [hsplit]
    have h1 := norm_add_le
      ((pw.f u - pw.f 0) * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ))
      (pw.f 0 * (((Real.exp (-(2 * (k : ℝ) * |u|)) *
        (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|)))) : ℝ) : ℂ))
    have ht1 :
        ‖(pw.f u - pw.f 0) * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ)‖ ≤
          L * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have harg : -((2 * (k : ℝ) + 1 / 2) * |u|) = -(2 * (k : ℝ) + 1 / 2) * |u| := by ring
      rw [harg]
      calc ‖pw.f u - pw.f 0‖ * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)
          ≤ (L * |u|) * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|) :=
            mul_le_mul_of_nonneg_right (hL u) (Real.exp_pos _).le
        _ = L * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by ring
    have ht2 :
        ‖pw.f 0 * (((Real.exp (-(2 * (k : ℝ) * |u|)) *
          (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|)))) : ℝ) : ℂ)‖ ≤
          (3 / 2 : ℝ) * ‖pw.f 0‖ * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by
      have hdiff := exp_neg_half_sub_exp_neg_two_le (abs_nonneg u)
      have hnn : 0 ≤ Real.exp (-(2 * (k : ℝ) * |u|)) *
          (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|))) :=
        mul_nonneg (Real.exp_pos _).le hdiff.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      have hprod_le :
          Real.exp (-(2 * (k : ℝ) * |u|)) * (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|))) ≤
            (3 / 2 : ℝ) * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by
        have hstep := mul_le_mul_of_nonneg_left hdiff.2 (Real.exp_pos (-(2 * (k : ℝ) * |u|))).le
        have hcomb :
            Real.exp (-(2 * (k : ℝ) * |u|)) * ((3 / 2 : ℝ) * |u| * Real.exp (-(|u| / 2))) =
              (3 / 2 : ℝ) * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by
          have hex : Real.exp (-(2 * (k : ℝ) * |u|)) * Real.exp (-(|u| / 2)) =
              Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-(2 * (k : ℝ) * |u|)) * ((3 / 2 : ℝ) * |u| * Real.exp (-(|u| / 2)))
              = (3 / 2 : ℝ) * (|u| * (Real.exp (-(2 * (k : ℝ) * |u|)) * Real.exp (-(|u| / 2)))) := by ring
            _ = (3 / 2 : ℝ) * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by rw [hex]
        linarith
      calc ‖pw.f 0‖ * (Real.exp (-(2 * (k : ℝ) * |u|)) *
              (Real.exp (-(|u| / 2)) - Real.exp (-(2 * |u|))))
          ≤ ‖pw.f 0‖ * ((3 / 2 : ℝ) * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|))) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = (3 / 2 : ℝ) * ‖pw.f 0‖ * (|u| * Real.exp (-(2 * (k : ℝ) + 1 / 2) * |u|)) := by ring
    dsimp [M]
    linarith
  have hG_int : ∀ k : ℕ, Integrable (G k) volume := fun k => by
    have hcont : Continuous (G k) := by
      dsimp only [G]
      have h1 : Continuous (fun u : ℝ => pw.f u * (Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) : ℂ)) :=
        pw.smooth.continuous.mul
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_abs |>.neg)))
      have h2 : Continuous (fun u : ℝ => pw.f 0 * (Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) : ℂ)) :=
        continuous_const.mul
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_abs |>.neg)))
      exact h1.sub h2
    exact Integrable.mono'
      ((integrable_abs_mul_exp_neg_mul_abs (α := 2 * (k : ℝ) + 1 / 2) (by positivity)).const_mul M)
      hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (hG_bound k))
  have hG_sum_norm : Summable (fun k : ℕ => ∫ u : ℝ, ‖G k u‖) := by
    have hdom : Summable (fun k : ℕ => M * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2)) := by
      have hbase : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) :=
        summable_inv_mul_add_pos (a := 1 / 4) (by norm_num)
      have hscaled := hbase.mul_left (2 * M)
      refine hscaled.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      have hden1 : 0 < (2 * (k : ℝ) + 1 / 2) ^ 2 := by positivity
      have hden2 : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 / 4) := by positivity
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hineq : 1 / (2 * (k : ℝ) + 1 / 2) ^ 2 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4)) := by
        rw [one_div_le_one_div hden1 hden2]
        nlinarith
      calc M * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2)
          = (2 * M) * (1 / (2 * (k : ℝ) + 1 / 2) ^ 2) := by ring
        _ ≤ (2 * M) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4))) :=
            mul_le_mul_of_nonneg_left hineq (by linarith)
    refine hdom.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg fun u => norm_nonneg _)
      (fun k => ?_)
    have hle := MeasureTheory.integral_mono (hG_int k).norm
      ((integrable_abs_mul_exp_neg_mul_abs (α := 2 * (k : ℝ) + 1 / 2) (by positivity)).const_mul M)
      (hG_bound k)
    rw [MeasureTheory.integral_const_mul,
        integral_abs_mul_exp_neg_mul_abs (α := 2 * (k : ℝ) + 1 / 2) (by positivity)] at hle
    exact hle
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum_norm
  rw [hswap.tsum_eq]
  -- Pointwise geometric series evaluation for all `u ≠ 0` (hence a.e. on `ℝ`)
  have hae : (fun u : ℝ => ∑' k : ℕ, G k u) =ᵐ[volume] exactArchimedeanIntegrand pw.f := by
    have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact Real.volume_singleton
    filter_upwards [hzero] with u hu
    have hu_ne : u ≠ 0 := by simpa using hu
    have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
    let r : ℝ := Real.exp (-(2 * |u|))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      dsimp [r]
      rw [Real.exp_lt_one_iff]
      linarith
    have hgeom : HasSum (fun k : ℕ => ((r : ℂ) ^ k)) ((1 - (r : ℂ))⁻¹) := by
      have hreal := hasSum_geometric_of_lt_one hr0 hr1
      have hcomp := Complex.ofRealCLM.hasSum hreal
      simpa [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sub] using hcomp
    let c : ℂ := pw.f u * (Real.exp (-(|u| / 2)) : ℂ) - pw.f 0 * (r : ℂ)
    have hmul_sum : HasSum (fun k : ℕ => c * ((r : ℂ) ^ k)) (c * (1 - (r : ℂ))⁻¹) :=
      hgeom.mul_left c
    have hfun_eq : (fun k : ℕ => G k u) = fun k : ℕ => c * ((r : ℂ) ^ k) := by
      ext k
      dsimp only [G, c, r]
      have h1 : Real.exp (-((2 * (k : ℝ) + 1 / 2) * |u|)) =
          Real.exp (-(|u| / 2)) * (Real.exp (-(2 * |u|))) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(2 * ((k : ℝ) + 1) * |u|)) =
          Real.exp (-(2 * |u|)) * (Real.exp (-(2 * |u|))) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      push_cast
      ring
    rw [hfun_eq, hmul_sum.tsum_eq]
    unfold exactArchimedeanIntegrand
    simp only [hu_ne, ↓reduceIte, div_eq_mul_inv, c, r, Complex.ofReal_sub, Complex.ofReal_one]
  exact MeasureTheory.integral_congr_ae hae

/-- **Unconditional Convergence of `criticalLineArchimedeanGammaIntegral T pw` to `exactArchimedeanDensityIntegral pw.f`:**
100% unconditionally evaluates the critical-line Archimedean contour integral in the
Guinand–Weil explicit formula for EVERY `pw : PaleyWienerTestFunction`! -/
theorem tendsto_criticalLineArchimedeanGammaIntegral_exact
    (pw : PaleyWienerTestFunction) :
    Tendsto (fun T : ℝ => criticalLineArchimedeanGammaIntegral T pw)
      atTop (𝓝 (exactArchimedeanDensityIntegral pw.f)) := by
  rw [← criticalLineArchimedeanFullIntegral_eq_exactArchimedeanDensityIntegral pw]
  exact tendsto_criticalLineArchimedeanGammaIntegral_fullLine pw

/-- **Sequential Convergence of `criticalLineArchimedeanGammaIntegral (u k) pw` Along Any `u k → ∞`:** -/
theorem tendsto_criticalLineArchimedeanGammaIntegral_exact_comp
    (pw : PaleyWienerTestFunction) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun k : ℕ => criticalLineArchimedeanGammaIntegral (u k) pw)
      atTop (𝓝 (exactArchimedeanDensityIntegral pw.f)) :=
  (tendsto_criticalLineArchimedeanGammaIntegral_exact pw).comp hu

end GeometricSingularityLoop
