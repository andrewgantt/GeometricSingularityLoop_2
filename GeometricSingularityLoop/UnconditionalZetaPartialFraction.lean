module

public import GeometricSingularityLoop.RiemannVonMangoldtZeroCountAsymptotic

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Involutive Conjugation Equivalence `ρ ↦ conj ρ` on `CriticalStripZero`:** -/
noncomputable def criticalStripZeroConjEquiv : CriticalStripZero ≃ CriticalStripZero where
  toFun := criticalStripZeroConj
  invFun := criticalStripZeroConj
  left_inv ρ := Subtype.ext (Complex.conj_conj ρ.val)
  right_inv ρ := Subtype.ext (Complex.conj_conj ρ.val)

@[simp] theorem criticalStripZeroConjEquiv_val (ρ : CriticalStripZero) :
    (criticalStripZeroConjEquiv ρ).val = starRingEnd ℂ ρ.val := rfl

/-- **Involutive Functional-Equation Equivalence `ρ ↦ 1 - ρ` on `CriticalStripZero`:** -/
noncomputable def criticalStripZeroOneSubEquiv : CriticalStripZero ≃ CriticalStripZero :=
  criticalStripZeroReflect.trans criticalStripZeroConjEquiv

@[simp] theorem criticalStripZeroOneSubEquiv_val (ρ : CriticalStripZero) :
    (criticalStripZeroOneSubEquiv ρ).val = 1 - ρ.val := by
  change starRingEnd ℂ (1 - starRingEnd ℂ ρ.val) = 1 - ρ.val
  rw [map_sub, map_one, Complex.conj_conj]

/-- **Multiplicity Invariance Under `criticalStripZeroOneSubEquiv`:** -/
theorem zetaZeroOrder_criticalStripZeroOneSubEquiv (ρ : CriticalStripZero) :
    zetaZeroOrder (criticalStripZeroOneSubEquiv ρ).val = zetaZeroOrder ρ.val := by
  rw [criticalStripZeroOneSubEquiv_val]
  exact zetaZeroOrder_one_sub ρ.property.1 ρ.property.2.1

/-- **Genus-1 Mittag-Leffler Partial-Fraction Summand Over `CriticalStripZero`:**
`m_ρ * ((s - ρ)⁻¹ + ρ⁻¹)`. -/
noncomputable def zetaZeroMittagLefflerTerm (s : ℂ) (ρ : CriticalStripZero) : ℂ :=
  (zetaZeroOrder ρ.val : ℂ) * ((s - ρ.val)⁻¹ + ρ.val⁻¹)

/-- **Global Genus-1 Mittag-Leffler Partial-Fraction Series Over All Critical-Strip Zeros:**
`∑' ρ : CriticalStripZero, ord_ρ(ζ) * ((s - ρ)⁻¹ + ρ⁻¹)`. -/
noncomputable def zetaZeroMittagLefflerSum (s : ℂ) : ℂ :=
  ∑' ρ : CriticalStripZero, zetaZeroMittagLefflerTerm s ρ

/-- **Quadratic-Decay Rational Form of `zetaZeroMittagLefflerTerm s ρ` (`s ≠ ρ`):** -/
theorem zetaZeroMittagLefflerTerm_eq_div {s : ℂ} (ρ : CriticalStripZero) (hs : s ≠ ρ.val) :
    zetaZeroMittagLefflerTerm s ρ =
      (zetaZeroOrder ρ.val : ℂ) * (s / ((s - ρ.val) * ρ.val)) := by
  have hρ0 : ρ.val ≠ 0 := fun h => by
    have h0 := ρ.property.1; rw [h, Complex.zero_re] at h0; linarith
  have hsub : s - ρ.val ≠ 0 := sub_ne_zero.mpr hs
  unfold zetaZeroMittagLefflerTerm
  rw [inv_add_inv hsub hρ0]
  congr 1
  have hnum : (s - ρ.val) + ρ.val = s := sub_add_cancel s ρ.val
  rw [hnum]

/-- **Vanishing of `zetaZeroMittagLefflerSum` at `s = 0`:** -/
@[simp] theorem zetaZeroMittagLefflerSum_zero :
    zetaZeroMittagLefflerSum 0 = 0 := by
  unfold zetaZeroMittagLefflerSum zetaZeroMittagLefflerTerm
  simp [zero_sub, inv_neg]

/-- **100% Unconditional Absolute Summability of `zetaZeroMittagLefflerTerm s` at Every `s : ℂ`:**
Combines finite unit-band enclosure for `‖ρ‖ < 2 * (‖s‖ + 1)` with the `O(‖ρ‖⁻²)` decay bound
from `summable_criticalStripZero_inv_norm_sq` for `‖ρ‖ ≥ 2 * (‖s‖ + 1)`. -/
theorem summable_norm_zetaZeroMittagLefflerTerm (s : ℂ) :
    Summable (fun ρ : CriticalStripZero => ‖zetaZeroMittagLefflerTerm s ρ‖) := by
  classical
  let N_s : ℕ := Nat.floor (2 * (‖s‖ + 1)) + 1
  let B_s : Finset ℂ := (Finset.range N_s).biUnion unitBandZeros
  let C_fin : ℝ := ∑ u ∈ B_s, ‖(s - u)⁻¹ + u⁻¹‖ * ‖u‖ ^ 2
  let K_s : ℝ := max C_fin (2 * ‖s‖)
  refine (summable_criticalStripZero_inv_norm_sq.mul_left K_s).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ρ => ?_)
  have hρ_pos : 0 < ‖ρ.val‖ := norm_pos_iff.mpr fun h => by
    have h0 := ρ.property.1; rw [h, Complex.zero_re] at h0; linarith
  by_cases hbig : 2 * (‖s‖ + 1) ≤ ‖ρ.val‖
  · have hs_ne : s ≠ ρ.val := fun h => by
      rw [h] at hbig; linarith [norm_nonneg ρ.val]
    have hdiff_ge : (1 / 2 : ℝ) * ‖ρ.val‖ ≤ ‖s - ρ.val‖ := by
      have htri : ‖ρ.val‖ ≤ ‖s - ρ.val‖ + ‖s‖ := by
        calc ‖ρ.val‖ = ‖(ρ.val - s) + s‖ := congrArg norm (by ring)
          _ ≤ ‖ρ.val - s‖ + ‖s‖ := norm_add_le _ _
          _ = ‖s - ρ.val‖ + ‖s‖ := by rw [norm_sub_rev]
      linarith
    rw [zetaZeroMittagLefflerTerm_eq_div ρ hs_ne, norm_mul, Complex.norm_natCast,
        norm_div, norm_mul]
    have hdiv_le : ‖s‖ / (‖s - ρ.val‖ * ‖ρ.val‖) ≤ (2 * ‖s‖) * ‖ρ.val‖⁻¹ ^ 2 := by
      have hden_pos : 0 < (1 / 2 : ℝ) * ‖ρ.val‖ * ‖ρ.val‖ := by positivity
      calc ‖s‖ / (‖s - ρ.val‖ * ‖ρ.val‖)
          ≤ ‖s‖ / ((1 / 2 : ℝ) * ‖ρ.val‖ * ‖ρ.val‖) :=
            div_le_div_of_nonneg_left (norm_nonneg s) hden_pos
              (mul_le_mul_of_nonneg_right hdiff_ge hρ_pos.le)
        _ = (2 * ‖s‖) * ‖ρ.val‖⁻¹ ^ 2 := by
            field_simp [hρ_pos.ne']
    calc (zetaZeroOrder ρ.val : ℝ) * (‖s‖ / (‖s - ρ.val‖ * ‖ρ.val‖))
        ≤ (zetaZeroOrder ρ.val : ℝ) * ((2 * ‖s‖) * ‖ρ.val‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
      _ ≤ (zetaZeroOrder ρ.val : ℝ) * (K_s * ‖ρ.val‖⁻¹ ^ 2) := by
          gcongr; exact le_max_right _ _
      _ = K_s * ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by ring
  · have hlt : ‖ρ.val‖ < 2 * (‖s‖ + 1) := not_le.mp hbig
    have him_lt : |ρ.val.im| < (N_s : ℝ) := by
      have h1 : |ρ.val.im| ≤ ‖ρ.val‖ := Complex.abs_im_le_norm ρ.val
      have h2 : 2 * (‖s‖ + 1) < (N_s : ℝ) := by
        dsimp only [N_s]; push_cast; exact Nat.lt_floor_add_one _
      linarith
    have hfl_lt : Nat.floor |ρ.val.im| < N_s := by
      have hle : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      exact_mod_cast lt_of_le_of_lt hle him_lt
    have hmem_B : ρ.val ∈ B_s := by
      refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hfl_lt, ?_⟩
      exact (mem_unitBandZeros_iff _ _).mpr
        ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
         Nat.lt_floor_add_one _, ρ.property.2.2⟩
    have hsingle : ‖(s - ρ.val)⁻¹ + ρ.val⁻¹‖ * ‖ρ.val‖ ^ 2 ≤ C_fin :=
      Finset.single_le_sum (f := fun u : ℂ => ‖(s - u)⁻¹ + u⁻¹‖ * ‖u‖ ^ 2)
        (fun _ _ => by positivity) hmem_B
    have hterm_le : ‖(s - ρ.val)⁻¹ + ρ.val⁻¹‖ ≤ C_fin * ‖ρ.val‖⁻¹ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hsingle (sq_nonneg ‖ρ.val‖⁻¹)
      have hcancel : ‖ρ.val‖ ^ 2 * ‖ρ.val‖⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
      rwa [mul_assoc, hcancel, mul_one] at hmul
    unfold zetaZeroMittagLefflerTerm
    rw [norm_mul, Complex.norm_natCast]
    calc (zetaZeroOrder ρ.val : ℝ) * ‖(s - ρ.val)⁻¹ + ρ.val⁻¹‖
        ≤ (zetaZeroOrder ρ.val : ℝ) * (C_fin * ‖ρ.val‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)
      _ ≤ (zetaZeroOrder ρ.val : ℝ) * (K_s * ‖ρ.val‖⁻¹ ^ 2) := by
          gcongr; exact le_max_left _ _
      _ = K_s * ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by ring

/-- **100% Unconditional Summability of `zetaZeroMittagLefflerTerm s` at Every `s : ℂ`:** -/
theorem summable_zetaZeroMittagLefflerTerm (s : ℂ) :
    Summable (zetaZeroMittagLefflerTerm s) :=
  (summable_norm_zetaZeroMittagLefflerTerm s).of_norm

/-- **Schwarz Conjugation Symmetry of `zetaZeroMittagLefflerSum` (`∀ s : ℂ`):** -/
theorem zetaZeroMittagLefflerSum_conj (s : ℂ) :
    zetaZeroMittagLefflerSum (starRingEnd ℂ s) =
      starRingEnd ℂ (zetaZeroMittagLefflerSum s) := by
  unfold zetaZeroMittagLefflerSum
  have hconj_tsum :
      starRingEnd ℂ (∑' ρ : CriticalStripZero, zetaZeroMittagLefflerTerm s ρ) =
        ∑' ρ : CriticalStripZero, starRingEnd ℂ (zetaZeroMittagLefflerTerm s ρ) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum
      (summable_zetaZeroMittagLefflerTerm s).hasSum).tsum_eq.symm
  rw [hconj_tsum, ← Equiv.tsum_eq criticalStripZeroConjEquiv]
  refine tsum_congr fun ρ => ?_
  unfold zetaZeroMittagLefflerTerm
  rw [criticalStripZeroConjEquiv_val, zetaZeroOrder_conj,
      map_mul, map_natCast, map_add, map_inv₀, map_inv₀, map_sub]

/-- **Exact Unconditional Identification `zetaZeroMittagLefflerSum 1 = 2 * exactLiCoeff 1`:**
Proves with ZERO hypotheses that `∑' ρ, ord_ρ(ζ) * ((1 - ρ)⁻¹ + ρ⁻¹) = 2 λ₁`. -/
theorem zetaZeroMittagLefflerSum_one_eq_two_mul_exactLiCoeff_one :
    zetaZeroMittagLefflerSum 1 = 2 * (exactLiCoeff 1 : ℂ) := by
  have him0 : (zetaZeroMittagLefflerSum 1).im = 0 := by
    have hc := zetaZeroMittagLefflerSum_conj 1
    rw [map_one] at hc
    have him := congrArg Complex.im hc
    rw [Complex.conj_im] at him
    linarith
  have hre_tsum :
      (zetaZeroMittagLefflerSum 1).re =
        ∑' ρ : CriticalStripZero, (zetaZeroMittagLefflerTerm 1 ρ).re :=
    (Complex.reCLM.hasSum (summable_zetaZeroMittagLefflerTerm 1).hasSum).tsum_eq.symm
  have hterm_re : ∀ ρ : CriticalStripZero,
      (zetaZeroMittagLefflerTerm 1 ρ).re =
        exactLiTerm 1 (criticalStripZeroOneSubEquiv ρ) + exactLiTerm 1 ρ := by
    intro ρ
    unfold zetaZeroMittagLefflerTerm exactLiTerm liOrb
    rw [criticalStripZeroOneSubEquiv_val,
        zetaZeroOrder_one_sub ρ.property.1 ρ.property.2.1]
    simp only [pow_one, sub_sub_cancel]
    rw [show (zetaZeroOrder ρ.val : ℂ) = ((zetaZeroOrder ρ.val : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, mul_add]
  have hsum_comp : Summable (fun ρ : CriticalStripZero =>
      exactLiTerm 1 (criticalStripZeroOneSubEquiv ρ)) :=
    (summable_exactLiTerm 1).comp_injective criticalStripZeroOneSubEquiv.injective
  have hre_eq : (zetaZeroMittagLefflerSum 1).re = 2 * exactLiCoeff 1 := by
    rw [hre_tsum, tsum_congr hterm_re,
        hsum_comp.tsum_add (summable_exactLiTerm 1),
        Equiv.tsum_eq criticalStripZeroOneSubEquiv]
    unfold exactLiCoeff
    ring
  apply Complex.ext
  · simpa using hre_eq
  · simpa using him0

/-- **Unconditional Functional-Equation Reflection Identity for `zetaZeroMittagLefflerSum` (`∀ s : ℂ`):**
`zetaZeroMittagLefflerSum (1 - s) + zetaZeroMittagLefflerSum s = 2 * exactLiCoeff 1`. -/
theorem zetaZeroMittagLefflerSum_one_sub_add (s : ℂ) :
    zetaZeroMittagLefflerSum (1 - s) + zetaZeroMittagLefflerSum s =
      2 * (exactLiCoeff 1 : ℂ) := by
  have hreindex :
      zetaZeroMittagLefflerSum (1 - s) =
        ∑' ρ : CriticalStripZero,
          zetaZeroMittagLefflerTerm (1 - s) (criticalStripZeroOneSubEquiv ρ) := by
    unfold zetaZeroMittagLefflerSum
    exact (Equiv.tsum_eq criticalStripZeroOneSubEquiv _).symm
  have hsum1 : Summable (fun ρ : CriticalStripZero =>
      zetaZeroMittagLefflerTerm (1 - s) (criticalStripZeroOneSubEquiv ρ)) :=
    (summable_zetaZeroMittagLefflerTerm (1 - s)).comp_injective
      criticalStripZeroOneSubEquiv.injective
  rw [hreindex]
  unfold zetaZeroMittagLefflerSum
  rw [← hsum1.tsum_add (summable_zetaZeroMittagLefflerTerm s)]
  have hcongr :
      (∑' ρ : CriticalStripZero,
        (zetaZeroMittagLefflerTerm (1 - s) (criticalStripZeroOneSubEquiv ρ) +
          zetaZeroMittagLefflerTerm s ρ)) =
      zetaZeroMittagLefflerSum 1 := by
    unfold zetaZeroMittagLefflerSum
    refine tsum_congr fun ρ => ?_
    unfold zetaZeroMittagLefflerTerm
    rw [criticalStripZeroOneSubEquiv_val,
        zetaZeroOrder_one_sub ρ.property.1 ρ.property.2.1]
    have hsub : (1 - s) - (1 - ρ.val) = -(s - ρ.val) := by ring
    rw [hsub, inv_neg]
    ring
  rw [hcongr, zetaZeroMittagLefflerSum_one_eq_two_mul_exactLiCoeff_one]

/-- **Unconditional Symmetry Value at `s = 1 / 2` (`zetaZeroMittagLefflerSum (1 / 2) = exactLiCoeff 1`):** -/
theorem zetaZeroMittagLefflerSum_half :
    zetaZeroMittagLefflerSum (1 / 2 : ℂ) = (exactLiCoeff 1 : ℂ) := by
  have h := zetaZeroMittagLefflerSum_one_sub_add (1 / 2 : ℂ)
  have hsub : (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hsub] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **Open Domain Complimentary to All Critical-Strip Zeros:** -/
def nonCriticalStripZeroSet : Set ℂ :=
  {s : ℂ | ∀ ρ : CriticalStripZero, s ≠ ρ.val}

/-- **Uniform Ball Separation From Critical-Strip Zeros Away From an Optional Excluded Zero:**
For any `z : ℂ` and any predicate excluding at most one zero (or none), if `z ≠ ρ.val` for all
`ρ` satisfying `P ρ`, there exist `r > 0` and `c > 0` such that on `Metric.ball z r`,
`r ≤ ‖w - ρ.val‖` and `c * ‖ρ.val‖ ≤ ‖w - ρ.val‖` for all `ρ` satisfying `P ρ`. -/
theorem exists_ball_linear_pole_bound (z : ℂ) (P : CriticalStripZero → Prop)
    (hne : ∀ ρ : CriticalStripZero, P ρ → z ≠ ρ.val) :
    ∃ (r c : ℝ), 0 < r ∧ r ≤ 1 / 2 ∧ 0 < c ∧
      ∀ w ∈ Metric.ball z r, ∀ ρ : CriticalStripZero, P ρ →
        r ≤ ‖w - ρ.val‖ ∧ c * ‖ρ.val‖ ≤ ‖w - ρ.val‖ := by
  classical
  let N : ℕ := Nat.floor |z.im| + 2
  let B_z : Finset ℂ := ((Finset.range N).biUnion unitBandZeros).erase z
  have hBz_cover : ∀ ρ : CriticalStripZero, P ρ → |ρ.val.im - z.im| < 1 → ρ.val ∈ B_z := by
    intro ρ hP him
    have h1 : |ρ.val.im| < |z.im| + 1 := by
      have htri : |ρ.val.im| - |z.im| ≤ |ρ.val.im - z.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h2 : |ρ.val.im| < (N : ℝ) := by
      have hfl : |z.im| < (Nat.floor |z.im| : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp only [N]; push_cast; linarith
    have hlt_N : Nat.floor |ρ.val.im| < N := by
      have hle : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      exact_mod_cast lt_of_le_of_lt hle h2
    refine Finset.mem_erase.mpr ⟨(hne ρ hP).symm, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  let r : ℝ :=
    if h : B_z.Nonempty then min (1 / 2) (B_z.inf' h (fun u => ‖z - u‖) / 2) else 1 / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with h
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro u hu
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm)
    · norm_num
  have hr_le : r ≤ 1 / 2 := by
    dsimp only [r]; split_ifs with h; exact min_le_left _ _; exact le_rfl
  let c : ℝ := min (1 / 2) (r / (2 * (‖z‖ + 1)))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  refine ⟨r, c, hr_pos, hr_le, hc_pos, fun w hw ρ hP => ?_⟩
  have hwz : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hr_dist : r ≤ ‖w - ρ.val‖ := by
    by_cases him : |ρ.val.im - z.im| < 1
    · have hρB : ρ.val ∈ B_z := hBz_cover ρ hP him
      have hneB : B_z.Nonempty := ⟨ρ.val, hρB⟩
      have h2r : 2 * r ≤ ‖z - ρ.val‖ := by
        dsimp only [r]
        rw [dite_eq_left hneB]
        have h1 : min (1 / 2 : ℝ) (B_z.inf' hneB (fun u => ‖z - u‖) / 2) ≤
            B_z.inf' hneB (fun u => ‖z - u‖) / 2 := min_le_right _ _
        have h2 : B_z.inf' hneB (fun u => ‖z - u‖) ≤ ‖z - ρ.val‖ := Finset.inf'_le _ hρB
        linarith
      have htri : ‖z - ρ.val‖ ≤ ‖w - z‖ + ‖w - ρ.val‖ := by
        calc ‖z - ρ.val‖ = ‖(z - w) + (w - ρ.val)‖ := congrArg norm (by ring)
          _ ≤ ‖z - w‖ + ‖w - ρ.val‖ := norm_add_le _ _
          _ = ‖w - z‖ + ‖w - ρ.val‖ := by rw [norm_sub_rev z w]
      linarith
    · have him_ge : 1 ≤ |ρ.val.im - z.im| := not_lt.mp him
      have hwz_im : |w.im - z.im| < r :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)) hwz
      have htri_im : |ρ.val.im - z.im| ≤ |w.im - z.im| + |w.im - ρ.val.im| := by
        have heq : ρ.val.im - z.im = (w.im - z.im) - (w.im - ρ.val.im) := by ring
        rw [heq]; exact abs_sub _ _
      have him_le_norm : |w.im - ρ.val.im| ≤ ‖w - ρ.val‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - ρ.val)
      linarith
  refine ⟨hr_dist, ?_⟩
  have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc ‖w‖ = ‖(w - z) + z‖ := congrArg norm (by ring)
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  by_cases hbig : 2 * (‖z‖ + 1) ≤ ‖ρ.val‖
  · have htri : ‖ρ.val‖ ≤ ‖w - ρ.val‖ + ‖w‖ := by
      calc ‖ρ.val‖ = ‖(ρ.val - w) + w‖ := congrArg norm (by ring)
        _ ≤ ‖ρ.val - w‖ + ‖w‖ := norm_add_le _ _
        _ = ‖w - ρ.val‖ + ‖w‖ := by rw [norm_sub_rev]
    calc c * ‖ρ.val‖ ≤ (1 / 2 : ℝ) * ‖ρ.val‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ ≤ ‖w - ρ.val‖ := by linarith
  · have hlt : ‖ρ.val‖ < 2 * (‖z‖ + 1) := not_le.mp hbig
    have hratio : ‖ρ.val‖ / (2 * (‖z‖ + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlt.le
    calc c * ‖ρ.val‖
        ≤ (r / (2 * (‖z‖ + 1))) * ‖ρ.val‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = r * (‖ρ.val‖ / (2 * (‖z‖ + 1))) := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hratio hr_pos.le
      _ ≤ ‖w - ρ.val‖ := by linarith

/-- **Openness of `nonCriticalStripZeroSet`:** -/
theorem isOpen_nonCriticalStripZeroSet : IsOpen nonCriticalStripZeroSet := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨r, _, hr_pos, _, _, hsep⟩ :=
    exists_ball_linear_pole_bound z (fun _ => True) (fun ρ _ => hz ρ)
  refine ⟨r, hr_pos, fun w hw ρ hEq => ?_⟩
  have hle := (hsep w hw ρ trivial).1
  rw [hEq, sub_self, norm_zero] at hle
  linarith

/-- **Unconditional Local-Uniform Analyticity of Masked Mittag-Leffler Sums on Pole-Avoiding Balls:** -/
theorem analyticAt_maskedZetaZeroMittagLefflerSum
    (z : ℂ) (P : CriticalStripZero → Prop) [DecidablePred P]
    (hne : ∀ ρ : CriticalStripZero, P ρ → z ≠ ρ.val) :
    AnalyticAt ℂ
      (fun w : ℂ => ∑' ρ : CriticalStripZero, if P ρ then zetaZeroMittagLefflerTerm w ρ else 0)
      z := by
  obtain ⟨r, c, hr_pos, hr_le, hc_pos, hsep⟩ := exists_ball_linear_pole_bound z P hne
  let K : ℝ := (‖z‖ + 1) / c
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ => ∑' ρ : CriticalStripZero, if P ρ then zetaZeroMittagLefflerTerm w ρ else 0)
      (Metric.ball z r) := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_criticalStripZero_inv_norm_sq.mul_left K) ?_ Metric.isOpen_ball ?_
    · intro ρ w hw
      by_cases hP : P ρ
      · simp only [hP, ↓reduceIte]
        have hw_ne : w - ρ.val ≠ 0 := by
          intro h0
          have hle := (hsep w hw ρ hP).1
          rw [h0, norm_zero] at hle
          linarith
        unfold zetaZeroMittagLefflerTerm
        exact ((differentiableAt_const _).mul
          ((((differentiableAt_id (x := w)).sub (differentiableAt_const _)).inv hw_ne).add
            (differentiableAt_const _))).differentiableWithinAt
      · simp only [hP, ↓reduceIte]
        exact differentiableWithinAt_const 0
    · intro ρ w hw
      by_cases hP : P ρ
      · simp only [hP, ↓reduceIte]
        have hw_ne : w ≠ ρ.val := fun hEq => by
          have hle := (hsep w hw ρ hP).1
          rw [hEq, sub_self, norm_zero] at hle
          linarith
        have hρ_pos : 0 < ‖ρ.val‖ := norm_pos_iff.mpr fun h => by
          have h0 := ρ.property.1; rw [h, Complex.zero_re] at h0; linarith
        have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
          have hwz : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
            calc ‖w‖ = ‖(w - z) + z‖ := congrArg norm (by ring)
              _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          linarith
        rw [zetaZeroMittagLefflerTerm_eq_div ρ hw_ne, norm_mul, Complex.norm_natCast,
            norm_div, norm_mul]
        have hdiv_le : ‖w‖ / (‖w - ρ.val‖ * ‖ρ.val‖) ≤ K * ‖ρ.val‖⁻¹ ^ 2 := by
          have hden_pos : 0 < c * ‖ρ.val‖ * ‖ρ.val‖ := by positivity
          calc ‖w‖ / (‖w - ρ.val‖ * ‖ρ.val‖)
              ≤ (‖z‖ + 1) / (‖w - ρ.val‖ * ‖ρ.val‖) :=
                div_le_div_of_nonneg_right hw_norm (by positivity)
            _ ≤ (‖z‖ + 1) / ((c * ‖ρ.val‖) * ‖ρ.val‖) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos
                  (mul_le_mul_of_nonneg_right (hsep w hw ρ hP).2 hρ_pos.le)
            _ = K * ‖ρ.val‖⁻¹ ^ 2 := by
                dsimp only [K]; field_simp [hc_pos.ne', hρ_pos.ne']
        calc (zetaZeroOrder ρ.val : ℝ) * (‖w‖ / (‖w - ρ.val‖ * ‖ρ.val‖))
            ≤ (zetaZeroOrder ρ.val : ℝ) * (K * ‖ρ.val‖⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
          _ = K * ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by ring
      · simp only [hP, ↓reduceIte, norm_zero]
        have : 0 ≤ K := by dsimp only [K]; positivity
        positivity
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))

/-- **Holomorphicity of `zetaZeroMittagLefflerSum` Across `nonCriticalStripZeroSet`:** -/
theorem differentiableOn_zetaZeroMittagLefflerSum :
    DifferentiableOn ℂ zetaZeroMittagLefflerSum nonCriticalStripZeroSet := by
  intro z hz
  have han := analyticAt_maskedZetaZeroMittagLefflerSum z (fun _ => True) (fun ρ _ => hz ρ)
  have heq : (fun w : ℂ => ∑' ρ : CriticalStripZero,
      if True then zetaZeroMittagLefflerTerm w ρ else 0) = zetaZeroMittagLefflerSum := by
    ext w; simp [zetaZeroMittagLefflerSum]
  rw [heq] at han
  exact han.differentiableAt.differentiableWithinAt

/-- **Global Mittag-Leffler Principal-Part Remainder for `logDeriv zetaMulSubOne`:**
Subtracts the global critical-strip zero series `zetaZeroMittagLefflerSum` from
`deriv zetaMulSubOne / zetaMulSubOne` and fills removable singularities at critical-strip zeros. -/
noncomputable def zetaMittagLefflerRemainder (s : ℂ) : ℂ :=
  let R₀ : ℂ → ℂ := fun w =>
    _root_.deriv zetaMulSubOne w / zetaMulSubOne w - zetaZeroMittagLefflerSum w
  if 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 then limUnder (𝓝[≠] s) R₀ else R₀ s

/-- **Exact Global Mittag-Leffler Partial-Fraction Decomposition of `ζ'(s)/ζ(s)`:**
For every `s ≠ 1` with `riemannZeta s ≠ 0`,
`zetaLogDeriv s = zetaZeroMittagLefflerSum s - (s - 1)⁻¹ + zetaMittagLefflerRemainder s`. -/
theorem zetaLogDeriv_eq_mittagLeffler_sub_pole_add_remainder
    {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    zetaLogDeriv s =
      zetaZeroMittagLefflerSum s - (s - 1)⁻¹ + zetaMittagLefflerRemainder s := by
  have hnot_zero : ¬ (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) := fun h => hz h.2.2
  have hrem : zetaMittagLefflerRemainder s =
      _root_.deriv zetaMulSubOne s / zetaMulSubOne s - zetaZeroMittagLefflerSum s := by
    unfold zetaMittagLefflerRemainder
    simp only [hnot_zero, ↓reduceIte]
  have hlog := zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne hs1 hz
  linear_combination hlog - hrem

/-- **100% Unconditional Analyticity of `zetaMittagLefflerRemainder` Across `{s : ℂ | -1 < s.re}`:**
Every pole of `deriv zetaMulSubOne / zetaMulSubOne` in `{s : ℂ | -1 < s.re}` cancels against its
exact multiplicity-weighted principal part in `zetaZeroMittagLefflerSum`! -/
theorem analyticAt_zetaMittagLefflerRemainder {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ zetaMittagLefflerRemainder s := by
  classical
  let R₀ : ℂ → ℂ := fun w =>
    _root_.deriv zetaMulSubOne w / zetaMulSubOne w - zetaZeroMittagLefflerSum w
  by_cases hcs : 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
  · let ρ₀ : CriticalStripZero := ⟨s, hcs.1, hcs.2.1, hcs.2.2⟩
    obtain ⟨H, hH_an, hH_ev⟩ := exists_analyticAt_logDeriv_zetaMulSubOne_sub_pole s
    let punct : ℂ → ℂ := fun w =>
      ∑' ρ : CriticalStripZero, if ρ ≠ ρ₀ then zetaZeroMittagLefflerTerm w ρ else 0
    have hpunct_an : AnalyticAt ℂ punct s :=
      analyticAt_maskedZetaZeroMittagLefflerSum s (fun ρ => ρ ≠ ρ₀)
        (fun ρ hne hEq => hne (Subtype.ext hEq.symm))
    let G : ℂ → ℂ := fun w =>
      H w - (zetaZeroOrder s : ℂ) * s⁻¹ - punct w
    have hG_an : AnalyticAt ℂ G s :=
      (hH_an.sub analyticAt_const).sub hpunct_an
    have hR0_ev : ∀ᶠ w in 𝓝[≠] s, R₀ w = G w := by
      filter_upwards [hH_ev] with w hw
      have hsplit : zetaZeroMittagLefflerSum w =
          zetaZeroMittagLefflerTerm w ρ₀ + punct w := by
        have h1 := (summable_zetaZeroMittagLefflerTerm w).tsum_eq_add_tsum_ite ρ₀
        unfold zetaZeroMittagLefflerSum
        rw [h1]
        congr 1
        refine tsum_congr fun ρ => ?_
        by_cases hρ : ρ = ρ₀ <;> simp [hρ]
      dsimp only [R₀, G, ρ₀] at hsplit ⊢
      rw [hsplit]
      unfold zetaZeroMittagLefflerTerm
      dsimp only
      linear_combination hw
    have hlim_G : Tendsto R₀ (𝓝[≠] s) (𝓝 (G s)) :=
      (hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hR0_ev.mono fun _ h => h.symm)
    have hlim_eq : limUnder (𝓝[≠] s) R₀ = G s := hlim_G.limUnder_eq
    obtain ⟨r, _, hr_pos, _, _, hsep⟩ :=
      exists_ball_linear_pole_bound s (fun ρ => ρ ≠ ρ₀)
        (fun ρ hne hEq => hne (Subtype.ext hEq.symm))
    have hR0_nhds : ∀ᶠ w in 𝓝 s, w ≠ s → R₀ w = G w :=
      eventually_nhdsWithin_iff.mp hR0_ev
    have hrem_ev : zetaMittagLefflerRemainder =ᶠ[𝓝 s] G := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), hR0_nhds]
        with w hw_ball hw_eq
      unfold zetaMittagLefflerRemainder
      by_cases hws : w = s
      · subst hws
        simp only [hcs]
        exact hlim_eq
      · have hw_not_cs : ¬ (0 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0) := by
          intro hcw
          let ρw : CriticalStripZero := ⟨w, hcw.1, hcw.2.1, hcw.2.2⟩
          have hne_w : ρw ≠ ρ₀ := fun hEq => hws (congrArg Subtype.val hEq)
          have hle := (hsep w hw_ball ρw hne_w).1
          dsimp only [ρw] at hle
          rw [sub_self, norm_zero] at hle
          linarith
        simp only [hw_not_cs, ↓reduceIte]
        exact hw_eq hws
    exact hG_an.congr hrem_ev.symm
  · have hs_non : s ∈ nonCriticalStripZeroSet := fun ρ hEq =>
      hcs ⟨hEq ▸ ρ.property.1, hEq ▸ ρ.property.2.1, hEq ▸ ρ.property.2.2⟩
    have hzs_ne : zetaMulSubOne s ≠ 0 := by
      by_cases hle0 : s.re ≤ 0
      · exact zetaMulSubOne_ne_zero_of_neg_one_lt_re_le_zero hs hle0
      · by_cases hge1 : 1 ≤ s.re
        · exact zetaMulSubOne_ne_zero_of_one_le_re hge1
        · have h0 : 0 < s.re := not_le.mp hle0
          have h1 : s.re < 1 := not_le.mp hge1
          have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have hzeta_ne : riemannZeta s ≠ 0 := fun hz => hcs ⟨h0, h1, hz⟩
          rw [zetaMulSubOne_of_ne_one hs1]
          exact mul_ne_zero (sub_ne_zero.mpr hs1) hzeta_ne
    have hlog_an : AnalyticAt ℂ (fun w => _root_.deriv zetaMulSubOne w / zetaMulSubOne w) s := by
      have ha := analyticOnNhd_zetaMulSubOne s (mem_univ s)
      exact ha.deriv.div ha hzs_ne
    have hml_an : AnalyticAt ℂ zetaZeroMittagLefflerSum s := by
      have han := analyticAt_maskedZetaZeroMittagLefflerSum s (fun _ => True)
        (fun ρ _ => hs_non ρ)
      have heq : (fun w : ℂ => ∑' ρ : CriticalStripZero,
          if True then zetaZeroMittagLefflerTerm w ρ else 0) = zetaZeroMittagLefflerSum := by
        ext w; simp [zetaZeroMittagLefflerSum]
      rwa [heq] at han
    have hR0_an : AnalyticAt ℂ R₀ s := hlog_an.sub hml_an
    have hrem_ev : zetaMittagLefflerRemainder =ᶠ[𝓝 s] R₀ := by
      filter_upwards [isOpen_nonCriticalStripZeroSet.mem_nhds hs_non] with w hw_non
      have hw_not_cs : ¬ (0 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0) := fun hcw =>
        hw_non ⟨w, hcw.1, hcw.2.1, hcw.2.2⟩ rfl
      unfold zetaMittagLefflerRemainder
      simp only [hw_not_cs, ↓reduceIte, R₀]
    exact hR0_an.congr hrem_ev.symm

/-- **Holomorphicity of `zetaMittagLefflerRemainder` Across the Open Half-Plane `{s : ℂ | -1 < s.re}`:** -/
theorem differentiableOn_zetaMittagLefflerRemainder :
    DifferentiableOn ℂ zetaMittagLefflerRemainder {s : ℂ | -1 < s.re} :=
  fun _ hs => (analyticAt_zetaMittagLefflerRemainder hs).differentiableAt.differentiableWithinAt

end GeometricSingularityLoop
