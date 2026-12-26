module

public import GeometricSingularityLoop.WeilPositivityCriterionEquivalence

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Universal Positive Norm Lower Bound on All Critical-Strip Zeros:**
Since `0` is not a critical-strip zero (`0 < ρ.re`) and `unitBandZeros 0` is finite,
there exists `d₀ > 0` such that every `ρ : CriticalStripZero` satisfies `d₀ ≤ ‖ρ.val‖`. -/
theorem exists_criticalStripZero_norm_pos_lower_bound :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ ρ : CriticalStripZero, d₀ ≤ ‖ρ.val‖ := by
  classical
  let B0 : Finset ℂ := unitBandZeros 0
  let d₀ : ℝ := if h : B0.Nonempty then min 1 (B0.inf' h (fun z => ‖z‖)) else 1
  have hd₀_pos : 0 < d₀ := by
    dsimp only [d₀]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro z hz
      have hz0 : 0 < z.re := ((mem_unitBandZeros_iff 0 z).mp hz).1
      exact norm_pos_iff.mpr fun h0 => by rw [h0, Complex.zero_re] at hz0; linarith
    · exact zero_lt_one
  have hd₀_le_one : d₀ ≤ 1 := by
    dsimp only [d₀]; split_ifs with h; exact min_le_left _ _; exact le_rfl
  refine ⟨d₀, hd₀_pos, hd₀_le_one, fun ρ => ?_⟩
  by_cases him : |ρ.val.im| < 1
  · have hmem : ρ.val ∈ B0 := (mem_unitBandZeros_iff 0 ρ.val).mpr
      ⟨ρ.property.1, ρ.property.2.1, by simp, by simpa using him, ρ.property.2.2⟩
    have hne : B0.Nonempty := ⟨ρ.val, hmem⟩
    dsimp only [d₀]
    rw [dite_eq_left hne]
    exact le_trans (min_le_right _ _) (Finset.inf'_le (fun z => ‖z‖) hmem)
  · have him_ge : 1 ≤ |ρ.val.im| := not_lt.mp him
    exact le_trans hd₀_le_one (le_trans him_ge (Complex.abs_im_le_norm ρ.val))

/-- **Global Summability of `ord_ρ(ζ) / ‖ρ‖²` Over All Critical-Strip Zeros:** -/
theorem summable_criticalStripZero_inv_norm_sq :
    Summable (fun ρ : CriticalStripZero => (zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by
  obtain ⟨d₀, hd₀_pos, hd₀_le1, hd₀⟩ := exists_criticalStripZero_norm_pos_lower_bound
  let C : ℝ := (2 / d₀) ^ 2
  refine (summable_criticalStripZero_inv_one_add_sq.mul_left C).of_nonneg_of_le
    (fun _ => by positivity) (fun ρ => ?_)
  have h1 : 1 + |ρ.val.im| ≤ (2 / d₀) * ‖ρ.val‖ := by
    have hle1 : (1 : ℝ) ≤ (1 / d₀) * ‖ρ.val‖ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hd₀_pos]; linarith [hd₀ ρ]
    have hle2 : |ρ.val.im| ≤ (1 / d₀) * ‖ρ.val‖ := by
      have h1_le : (1 : ℝ) ≤ 1 / d₀ := by rw [le_div_iff₀ hd₀_pos]; linarith
      calc |ρ.val.im| ≤ ‖ρ.val‖ := Complex.abs_im_le_norm ρ.val
        _ = 1 * ‖ρ.val‖ := (one_mul _).symm
        _ ≤ (1 / d₀) * ‖ρ.val‖ := mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
    calc 1 + |ρ.val.im| ≤ (1 / d₀) * ‖ρ.val‖ + (1 / d₀) * ‖ρ.val‖ := add_le_add hle1 hle2
      _ = (2 / d₀) * ‖ρ.val‖ := by ring
  have hnorm_pos : 0 < ‖ρ.val‖ := lt_of_lt_of_le hd₀_pos (hd₀ ρ)
  have hinv : ‖ρ.val‖⁻¹ ≤ (2 / d₀) * (1 + |ρ.val.im|)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hnorm_pos]
    have hmul : (2 / d₀) * (1 + |ρ.val.im|)⁻¹ * ‖ρ.val‖ =
        ((2 / d₀) * ‖ρ.val‖) / (1 + |ρ.val.im|) := by ring
    rw [hmul, one_le_div (by positivity)]
    exact h1
  have hsq : ‖ρ.val‖⁻¹ ^ 2 ≤ C * (1 + |ρ.val.im|)⁻¹ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hinv 2
    calc ‖ρ.val‖⁻¹ ^ 2 ≤ ((2 / d₀) * (1 + |ρ.val.im|)⁻¹) ^ 2 := hpow
      _ = C * (1 + |ρ.val.im|)⁻¹ ^ 2 := by dsimp [C]; ring
  calc (zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2
      ≤ (zetaZeroOrder ρ.val : ℝ) * (C * (1 + |ρ.val.im|)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = C * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by ring

/-- **Li Orbital Coordinate `w(ρ) := 1 - 1 / ρ`:** -/
noncomputable def liOrb (ρ : ℂ) : ℂ := 1 - ρ⁻¹

/-- **Exact Modulus-Squared Identity for `liOrb ρ`:**
For every `ρ ≠ 0`, `‖1 - 1/ρ‖² = 1 + (1 - 2 Re(ρ)) / ‖ρ‖²`. -/
theorem norm_sq_liOrb {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liOrb ρ‖ ^ 2 = 1 + (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hnorm_sq_ne : ‖ρ‖ ^ 2 ≠ 0 := (pow_pos hnorm_pos 2).ne'
  have hrewrite : liOrb ρ = (ρ - 1) / ρ := by
    unfold liOrb; field_simp [hρ]
  rw [hrewrite, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  have hden_eq : ρ.re * ρ.re + ρ.im * ρ.im = ‖ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hden_eq]
  field_simp [hnorm_sq_ne]
  linear_combination hden_eq

/-- **Critical-Line Modulus Characterization (`‖liOrb ρ‖ = 1 ↔ Re(ρ) = 1/2`):** -/
theorem norm_liOrb_eq_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liOrb ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hρ) 2
  constructor
  · intro h
    have hsq := norm_sq_liOrb hρ
    rw [h, one_pow] at hsq
    have h0 : (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 = 0 := by linarith
    have hnum : 1 - 2 * ρ.re = 0 := (div_eq_zero_iff.mp h0).resolve_right hnorm_pos.ne'
    linarith
  · intro hre
    have hsq := norm_sq_liOrb hρ
    rw [hre] at hsq
    have hsq1 : ‖liOrb ρ‖ ^ 2 = 1 := by linarith [show (1 - 2 * (1 / 2 : ℝ)) / ‖ρ‖ ^ 2 = 0 by norm_num]
    nlinarith [norm_nonneg (liOrb ρ)]

/-- **Off-Line Left-Half Characterization (`1 < ‖liOrb ρ‖ ↔ Re(ρ) < 1/2`):** -/
theorem one_lt_norm_liOrb_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    1 < ‖liOrb ρ‖ ↔ ρ.re < 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hρ) 2
  constructor
  · intro h
    have hsq : 1 < ‖liOrb ρ‖ ^ 2 := by nlinarith [norm_nonneg (liOrb ρ)]
    rw [norm_sq_liOrb hρ] at hsq
    have hpos : 0 < (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by linarith
    have hnum : 0 < 1 - 2 * ρ.re := (div_pos_iff_of_pos_right hnorm_pos).mp hpos
    linarith
  · intro hre
    have hnum : 0 < 1 - 2 * ρ.re := by linarith
    have hpos : 0 < (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := div_pos hnum hnorm_pos
    have hsq : 1 < ‖liOrb ρ‖ ^ 2 := by rw [norm_sq_liOrb hρ]; linarith
    nlinarith [norm_nonneg (liOrb ρ)]

/-- **Elementary Binomial Quadratic Tail Inequality:**
For any `x ≥ 0` and `m : ℕ`,
`∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * x ^ k ≤ (m : ℝ) ^ 2 * x ^ 2 * (1 + x) ^ m`. -/
theorem sum_choose_ge_two_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * x ^ k) ≤
      (m : ℝ) ^ 2 * x ^ 2 * (1 + x) ^ m := by
  have hchoose_mul : ∀ a b : ℕ, (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
    intro a b
    have h := Nat.add_one_mul_choose_eq a b
    rw [h]
    ring
  cases m with
  | zero => simp
  | succ m1 =>
    cases m1 with
    | zero => simp; positivity
    | succ m2 =>
      let n := m2 + 2
      have hterm : ∀ k ∈ Finset.Icc 2 n,
          (n.choose k : ℝ) * x ^ k ≤
            (n : ℝ) ^ 2 * x ^ 2 * ((m2.choose (k - 2) : ℝ) * x ^ (k - 2)) := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
        have hstep1 : (j + 2) * (m2 + 2).choose (j + 2) = (m2 + 2) * (m2 + 1).choose (j + 1) :=
          hchoose_mul (m2 + 1) (j + 1)
        have hstep2 : (j + 1) * (m2 + 1).choose (j + 1) = (m2 + 1) * m2.choose j :=
          hchoose_mul m2 j
        have hcomb : (j + 2) * (j + 1) * (m2 + 2).choose (j + 2) =
            (m2 + 2) * (m2 + 1) * m2.choose j := by
          calc (j + 2) * (j + 1) * (m2 + 2).choose (j + 2)
              = (j + 1) * ((j + 2) * (m2 + 2).choose (j + 2)) := by ring
            _ = (j + 1) * ((m2 + 2) * (m2 + 1).choose (j + 1)) := by rw [hstep1]
            _ = (m2 + 2) * ((j + 1) * (m2 + 1).choose (j + 1)) := by ring
            _ = (m2 + 2) * ((m2 + 1) * m2.choose j) := by rw [hstep2]
            _ = (m2 + 2) * (m2 + 1) * m2.choose j := by ring
        have hch_le : ((m2 + 2).choose (j + 2) : ℝ) ≤ ((m2 + 2 : ℝ) ^ 2) * (m2.choose j : ℝ) := by
          have h1 : (m2 + 2).choose (j + 2) ≤ (j + 2) * (j + 1) * (m2 + 2).choose (j + 2) :=
            Nat.le_mul_of_pos_left _ (by positivity)
          have h2 : (m2 + 2) * (m2 + 1) * m2.choose j ≤ (m2 + 2) * (m2 + 2) * m2.choose j := by
            gcongr; omega
          have hnat : (m2 + 2).choose (j + 2) ≤ (m2 + 2) * (m2 + 2) * m2.choose j :=
            le_trans h1 (hcomb ▸ h2)
          have hcast : ((m2 + 2).choose (j + 2) : ℝ) ≤
              (((m2 + 2) * (m2 + 2) * m2.choose j : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          push_cast at hcast
          linarith [show ((m2 : ℝ) + 2) * ((m2 : ℝ) + 2) * (m2.choose j : ℝ) =
              ((m2 : ℝ) + 2) ^ 2 * (m2.choose j : ℝ) by ring]
        have hpow_eq : x ^ (j + 2) = x ^ 2 * x ^ j := by rw [pow_add, mul_comm]
        have hsub : j + 2 - 2 = j := by omega
        rw [hsub, hpow_eq]
        calc (n.choose (j + 2) : ℝ) * (x ^ 2 * x ^ j)
            ≤ ((n : ℝ) ^ 2 * (m2.choose j : ℝ)) * (x ^ 2 * x ^ j) := by
              have hcast_n : (n : ℝ) = (m2 : ℝ) + 2 := by dsimp [n]; push_cast; ring
              rw [hcast_n]
              exact mul_le_mul_of_nonneg_right hch_le (by positivity)
          _ = (n : ℝ) ^ 2 * x ^ 2 * ((m2.choose j : ℝ) * x ^ j) := by ring
      have hsum_le := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum_le
      have hshift :
          (∑ k ∈ Finset.Icc 2 n, (m2.choose (k - 2) : ℝ) * x ^ (k - 2)) =
            ∑ j ∈ Finset.range (m2 + 1), (m2.choose j : ℝ) * x ^ j := by
        refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
          exact Finset.mem_range.mpr (by dsimp [n] at hkn; omega)
        · intro a ha b hb hab
          rcases Finset.mem_Icc.mp ha with ⟨ha2, _⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb2, _⟩
          dsimp only at hab
          omega
        · intro j hj
          have hjm : j < m2 + 1 := Finset.mem_range.mp hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by dsimp [n]; omega⟩, by dsimp only; omega⟩
        · intro k _; rfl
      have hbinom : (∑ j ∈ Finset.range (m2 + 1), (m2.choose j : ℝ) * x ^ j) = (1 + x) ^ m2 := by
        rw [add_comm (1 : ℝ) x, add_pow]
        refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
      have hpow_le : (1 + x) ^ m2 ≤ (1 + x) ^ n :=
        pow_le_pow_right₀ (by linarith) (by dsimp [n]; omega)
      calc (∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * x ^ k)
          ≤ (n : ℝ) ^ 2 * x ^ 2 * (1 + x) ^ m2 := by rwa [hshift, hbinom] at hsum_le
        _ ≤ (n : ℝ) ^ 2 * x ^ 2 * (1 + x) ^ n :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Uniform Pointwise Real-Part Bound on `|(1 - (1 - 1/ρ)^m).re|` for All `0 < ρ.re < 1`:**
`|(1 - (1 - 1/ρ)^m).re| ≤ ((m : ℝ) + (m : ℝ)^2 * (1 + ‖ρ‖⁻¹)^m) * ‖ρ‖⁻¹ ^ 2`. -/
theorem abs_re_one_sub_liOrb_pow_le {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (m : ℕ) :
    |(1 - (liOrb ρ) ^ m).re| ≤
      ((m : ℝ) + (m : ℝ) ^ 2 * (1 + ‖ρ‖⁻¹) ^ m) * ‖ρ‖⁻¹ ^ 2 := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; linarith
  let u : ℂ := -ρ⁻¹
  have hli : liOrb ρ = 1 + u := by unfold liOrb; dsimp only [u]; ring
  rw [hli, add_comm, add_pow]
  have hsplit : (∑ k ∈ Finset.range (m + 1), u ^ k * 1 ^ (m - k) * (m.choose k : ℂ)) =
      1 + (m : ℂ) * u + ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k := by
    cases m with
    | zero => simp
    | succ m1 =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      cases m1 with
      | zero => simp; ring
      | succ m2 =>
        rw [Finset.sum_range_succ']
        have hIcc : (∑ k ∈ Finset.Icc 2 (m2 + 2), ((m2 + 2).choose k : ℂ) * u ^ k) =
            ∑ x ∈ Finset.range (m2 + 1), u ^ (x + 2) * ((m2 + 2).choose (x + 2) : ℂ) := by
          refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            rcases Finset.mem_Icc.mp ha with ⟨ha2, _⟩
            rcases Finset.mem_Icc.mp hb with ⟨hb2, _⟩
            dsimp only at hab
            omega
          · intro j hj
            have hjm : j < m2 + 1 := Finset.mem_range.mp hj
            exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk2, _⟩
            have hkeq : k - 2 + 2 = k := by omega
            rw [hkeq, mul_comm]
        rw [hIcc]
        simp only [Nat.choose_one_right, pow_one, zero_add]
        ring
  rw [hsplit]
  have hsub : (1 : ℂ) - (1 + (m : ℂ) * u + ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k) =
      (m : ℂ) * ρ⁻¹ - ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k := by
    dsimp only [u]; ring
  rw [hsub, Complex.sub_re]
  have hlin : |((m : ℂ) * ρ⁻¹).re| ≤ (m : ℝ) * ‖ρ‖⁻¹ ^ 2 := by
    have hre_inv : (ρ⁻¹).re = ρ.re / ‖ρ‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hmul_re : ((m : ℂ) * ρ⁻¹).re = (m : ℝ) * (ρ⁻¹).re := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hmul_re, hre_inv, abs_of_nonneg (by positivity)]
    rw [div_eq_mul_inv, ← inv_pow]
    calc (m : ℝ) * (ρ.re * ‖ρ‖⁻¹ ^ 2)
        ≤ (m : ℝ) * (1 * ‖ρ‖⁻¹ ^ 2) := by gcongr
      _ = (m : ℝ) * ‖ρ‖⁻¹ ^ 2 := by ring
  have htail : |(∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k).re| ≤
      (m : ℝ) ^ 2 * ‖ρ‖⁻¹ ^ 2 * (1 + ‖ρ‖⁻¹) ^ m := by
    have hu_norm : ‖u‖ = ‖ρ‖⁻¹ := by dsimp only [u]; rw [norm_neg, norm_inv]
    calc |(∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k).re|
        ≤ ‖∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ Finset.Icc 2 m, ‖(m.choose k : ℂ) * u ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * ‖ρ‖⁻¹ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [norm_mul, Complex.norm_natCast, norm_pow, hu_norm]
      _ ≤ (m : ℝ) ^ 2 * ‖ρ‖⁻¹ ^ 2 * (1 + ‖ρ‖⁻¹) ^ m := sum_choose_ge_two_le (by positivity) m
  calc |((m : ℂ) * ρ⁻¹).re - (∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k).re|
      ≤ |((m : ℂ) * ρ⁻¹).re| + |(∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * u ^ k).re| := abs_sub _ _
    _ ≤ (m : ℝ) * ‖ρ‖⁻¹ ^ 2 + (m : ℝ) ^ 2 * ‖ρ‖⁻¹ ^ 2 * (1 + ‖ρ‖⁻¹) ^ m := add_le_add hlin htail
    _ = ((m : ℝ) + (m : ℝ) ^ 2 * (1 + ‖ρ‖⁻¹) ^ m) * ‖ρ‖⁻¹ ^ 2 := by ring

/-- **Exact `n`-th Li Summand with Analytic Zero Multiplicity:** -/
noncomputable def exactLiTerm (n : ℕ) (ρ : CriticalStripZero) : ℝ :=
  (zetaZeroOrder ρ.val : ℝ) * (1 - (liOrb ρ.val) ^ n).re

/-- **100% Unconditional Absolute Summability of the `n`-th Li Series Over `CriticalStripZero`:** -/
theorem summable_norm_exactLiTerm (n : ℕ) :
    Summable (fun ρ : CriticalStripZero => ‖exactLiTerm n ρ‖) := by
  obtain ⟨d₀, hd₀_pos, _, hd₀⟩ := exists_criticalStripZero_norm_pos_lower_bound
  let K : ℝ := (n : ℝ) + (n : ℝ) ^ 2 * (1 + d₀⁻¹) ^ n
  refine (summable_criticalStripZero_inv_norm_sq.mul_left K).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ρ => ?_)
  dsimp only [exactLiTerm]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hinv_le : ‖ρ.val‖⁻¹ ≤ d₀⁻¹ := inv_anti₀ hd₀_pos (hd₀ ρ)
  have h1 := abs_re_one_sub_liOrb_pow_le ρ.property.1 ρ.property.2.1 n
  have h2 : (n : ℝ) + (n : ℝ) ^ 2 * (1 + ‖ρ.val‖⁻¹) ^ n ≤ K := by
    dsimp only [K]; gcongr
  calc (zetaZeroOrder ρ.val : ℝ) * |(1 - (liOrb ρ.val) ^ n).re|
      ≤ (zetaZeroOrder ρ.val : ℝ) * (((n : ℝ) + (n : ℝ) ^ 2 * (1 + ‖ρ.val‖⁻¹) ^ n) * ‖ρ.val‖⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ (zetaZeroOrder ρ.val : ℝ) * (K * ‖ρ.val‖⁻¹ ^ 2) := by gcongr
    _ = K * ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by ring

/-- **100% Unconditional Summability of `exactLiTerm n`:** -/
theorem summable_exactLiTerm (n : ℕ) : Summable (exactLiTerm n) :=
  (summable_norm_exactLiTerm n).of_norm

/-- **Exact `n`-th Li Coefficient `λ_n := ∑' ρ : CriticalStripZero, ord_ρ(ζ) * Re(1 - (1 - 1/ρ)^n)`:** -/
noncomputable def exactLiCoeff (n : ℕ) : ℝ :=
  ∑' ρ : CriticalStripZero, exactLiTerm n ρ

/-- **Forward Direction of Li's (1997) Criterion (`_root_.RiemannHypothesis → ∀ n, 0 ≤ exactLiCoeff n`):** -/
theorem exactLiCoeff_nonneg_of_riemannHypothesis
    (hRH : _root_.RiemannHypothesis) (n : ℕ) : 0 ≤ exactLiCoeff n := by
  unfold exactLiCoeff
  refine tsum_nonneg fun ρ => ?_
  dsimp only [exactLiTerm]
  have hhalf : ρ.val.re = 1 / 2 :=
    critical_strip_re_eq_half_of_RH hRH ρ.property.1 ρ.property.2.1 ρ.property.2.2
  have hρ0 : ρ.val ≠ 0 := fun h => by rw [h, Complex.zero_re] at hhalf; norm_num at hhalf
  have hnorm1 : ‖liOrb ρ.val‖ = 1 := (norm_liOrb_eq_one_iff hρ0).mpr hhalf
  have hre_le : ((liOrb ρ.val) ^ n).re ≤ 1 := by
    calc ((liOrb ρ.val) ^ n).re ≤ ‖(liOrb ρ.val) ^ n‖ := Complex.re_le_norm _
      _ = ‖liOrb ρ.val‖ ^ n := norm_pow _ _
      _ = 1 := by rw [hnorm1, one_pow]
  have hpos : 0 ≤ (1 - (liOrb ρ.val) ^ n).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  exact mul_nonneg (Nat.cast_nonneg _) hpos

/-- **Existence of a Maximal-Modulus Li Orbital Zero Whenever an Off-Line Zero Exists:** -/
theorem exists_max_norm_liOrb
    (ρ₀ : CriticalStripZero) (hlt : ρ₀.val.re < 1 / 2) :
    ∃ ρ_max : CriticalStripZero,
      1 < ‖liOrb ρ_max.val‖ ∧
      ∀ ρ : CriticalStripZero, ‖liOrb ρ.val‖ ≤ ‖liOrb ρ_max.val‖ := by
  classical
  have hρ₀0 : ρ₀.val ≠ 0 := fun h => by
    have := ρ₀.property.1; rw [h, Complex.zero_re] at this; linarith
  have hR0_gt : 1 < ‖liOrb ρ₀.val‖ := (one_lt_norm_liOrb_iff hρ₀0).mpr hlt
  let δ : ℝ := ‖liOrb ρ₀.val‖ ^ 2 - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith [norm_nonneg (liOrb ρ₀.val)]
  -- Every critical-strip zero with `‖liOrb ρ‖ ≥ ‖liOrb ρ₀‖` has `|ρ.im| ≤ √(1/δ) < N`
  let N : ℕ := Nat.floor (1 / Real.sqrt δ) + 2
  let B : Finset ℂ := (Finset.range N).biUnion unitBandZeros
  have hB_cover : ∀ ρ : CriticalStripZero, ‖liOrb ρ₀.val‖ ≤ ‖liOrb ρ.val‖ → ρ.val ∈ B := by
    intro ρ hge
    have hρ0 : ρ.val ≠ 0 := fun h => by
      have := ρ.property.1; rw [h, Complex.zero_re] at this; linarith
    have hsq_ge : 1 + δ ≤ ‖liOrb ρ.val‖ ^ 2 := by
      dsimp [δ]; nlinarith [norm_nonneg (liOrb ρ₀.val), norm_nonneg (liOrb ρ.val)]
    rw [norm_sq_liOrb hρ0] at hsq_ge
    have h1 : δ ≤ (1 - 2 * ρ.val.re) / ‖ρ.val‖ ^ 2 := by linarith
    have h2 : (1 - 2 * ρ.val.re) / ‖ρ.val‖ ^ 2 ≤ 1 / ‖ρ.val‖ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [ρ.property.1]) (sq_nonneg _)
    have hnorm_sq_le : ‖ρ.val‖ ^ 2 ≤ 1 / δ := by
      have h3 : δ ≤ 1 / ‖ρ.val‖ ^ 2 := le_trans h1 h2
      have hpos_n : 0 < ‖ρ.val‖ ^ 2 := pow_pos (norm_pos_iff.mpr hρ0) 2
      rw [le_div_iff₀ hδ_pos]
      have h4 := (le_div_iff₀ hpos_n).mp h3
      linarith
    have him_le : |ρ.val.im| ≤ 1 / Real.sqrt δ := by
      have him_sq : |ρ.val.im| ^ 2 ≤ (1 / Real.sqrt δ) ^ 2 := by
        calc |ρ.val.im| ^ 2 ≤ ‖ρ.val‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm ρ.val) 2
          _ ≤ 1 / δ := hnorm_sq_le
          _ = (1 / Real.sqrt δ) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt hδ_pos.le]
      nlinarith [abs_nonneg ρ.val.im, show (0 : ℝ) ≤ 1 / Real.sqrt δ by positivity]
    have hlt_N : Nat.floor |ρ.val.im| < N := by
      have hle_fl : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      have hlt_N_real : |ρ.val.im| < (N : ℝ) := by
        have hfl := Nat.lt_floor_add_one (1 / Real.sqrt δ)
        dsimp [N]; push_cast; linarith
      exact_mod_cast lt_of_le_of_lt hle_fl hlt_N_real
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  have hρ₀_in : ρ₀.val ∈ B := hB_cover ρ₀ le_rfl
  obtain ⟨z_max, hz_mem, hz_max⟩ :=
    Finset.exists_max_image B (fun z => ‖liOrb z‖) ⟨ρ₀.val, hρ₀_in⟩
  rcases Finset.mem_biUnion.mp hz_mem with ⟨k, _, hzk⟩
  rcases (mem_unitBandZeros_iff k z_max).mp hzk with ⟨hz0, hz1, _, _, hzz⟩
  let ρ_max : CriticalStripZero := ⟨z_max, hz0, hz1, hzz⟩
  refine ⟨ρ_max, lt_of_lt_of_le hR0_gt (hz_max ρ₀.val hρ₀_in), fun ρ => ?_⟩
  by_cases hge : ‖liOrb ρ₀.val‖ ≤ ‖liOrb ρ.val‖
  · exact hz_max ρ.val (hB_cover ρ hge)
  · exact le_trans (le_of_lt (not_le.mp hge)) (hz_max ρ₀.val hρ₀_in)

/-- **Li Generating Power Series `G_Li(z) := ∑' n, λ_{n+1} z^{n+1}`:** -/
noncomputable def liGeneratingSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1)

/-- **Symmetrized Spectral Resolvent Term for Li's Generating Function:**
`T_ρ(z) := ord_ρ(ζ) * (z / (1 - z)) * (1 / ((1 - z) ρ + z) + 1 / ((1 - z) conj ρ + z)) / 2`. -/
noncomputable def liSpectralTerm (ρ : CriticalStripZero) (z : ℂ) : ℂ :=
  (zetaZeroOrder ρ.val : ℂ) * (z / (1 - z)) *
    (((1 - z) * ρ.val + z)⁻¹ + ((1 - z) * starRingEnd ℂ ρ.val + z)⁻¹) / 2

/-- **Li Spectral Resolvent Series `H_Li(z) := ∑' ρ : CriticalStripZero, T_ρ(z)`:** -/
noncomputable def liSpectralSeries (z : ℂ) : ℂ :=
  ∑' ρ : CriticalStripZero, liSpectralTerm ρ z

/-- **Geometric Series Identity for a Single Zero `ρ` on `‖z‖ < min 1 ‖liOrb ρ‖⁻¹`:** -/
theorem hasSum_exactLiTerm_geom {ρ : CriticalStripZero} {z : ℂ}
    (hz1 : ‖z‖ < 1) (hzw : ‖liOrb ρ.val * z‖ < 1) :
    HasSum (fun n : ℕ => (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) (liSpectralTerm ρ z) := by
  have hρ0 : ρ.val ≠ 0 := fun h => by
    have := ρ.property.1; rw [h, Complex.zero_re] at this; linarith
  have hcρ0 : starRingEnd ℂ ρ.val ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hρ0
  let w : ℂ := liOrb ρ.val
  have hcw_eq : starRingEnd ℂ w = liOrb (starRingEnd ℂ ρ.val) := by
    dsimp only [w, liOrb]; rw [map_sub, map_one, map_inv₀]
  have hzcw : ‖starRingEnd ℂ w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, ← norm_mul]; exact hzw
  have hgeom1 : HasSum (fun n : ℕ => z ^ (n + 1)) (z / (1 - z)) := by
    have h := (hasSum_geometric_of_norm_lt_one hz1).mul_left z
    simpa [pow_succ', div_eq_mul_inv] using h
  have hgeom_w : HasSum (fun n : ℕ => (w * z) ^ (n + 1)) (w * z / (1 - w * z)) := by
    have h := (hasSum_geometric_of_norm_lt_one hzw).mul_left (w * z)
    simpa [pow_succ', div_eq_mul_inv] using h
  have hgeom_cw :
      HasSum (fun n : ℕ => (starRingEnd ℂ w * z) ^ (n + 1))
        (starRingEnd ℂ w * z / (1 - starRingEnd ℂ w * z)) := by
    have h := (hasSum_geometric_of_norm_lt_one hzcw).mul_left (starRingEnd ℂ w * z)
    simpa [pow_succ', div_eq_mul_inv] using h
  have hdiff_w : HasSum (fun n : ℕ => (1 - w ^ (n + 1)) * z ^ (n + 1))
      (z / (1 - z) - w * z / (1 - w * z)) := by
    have h := hgeom1.sub hgeom_w
    refine h.congr_fun fun n => ?_; rw [mul_pow]; ring
  have hdiff_cw : HasSum (fun n : ℕ => (1 - (starRingEnd ℂ w) ^ (n + 1)) * z ^ (n + 1))
      (z / (1 - z) - starRingEnd ℂ w * z / (1 - starRingEnd ℂ w * z)) := by
    have h := hgeom1.sub hgeom_cw
    refine h.congr_fun fun n => ?_; rw [mul_pow]; ring
  have havg := ((hdiff_w.add hdiff_cw).mul_left ((zetaZeroOrder ρ.val : ℂ) / 2))
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hz1; linarith
  have h1wz_ne : 1 - w * z ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hzw; linarith
  have h1cwz_ne : 1 - starRingEnd ℂ w * z ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hzcw; linarith
  have hden_ρ : (1 - z) * ρ.val + z ≠ 0 := by
    have heq : (1 - z) * ρ.val + z = ρ.val * (1 - w * z) := by
      dsimp only [w, liOrb]; field_simp [hρ0]; ring
    rw [heq]; exact mul_ne_zero hρ0 h1wz_ne
  have hden_cρ : (1 - z) * starRingEnd ℂ ρ.val + z ≠ 0 := by
    have heq : (1 - z) * starRingEnd ℂ ρ.val + z =
        starRingEnd ℂ ρ.val * (1 - starRingEnd ℂ w * z) := by
      rw [hcw_eq]; unfold liOrb; field_simp [hcρ0]; ring
    rw [heq]; exact mul_ne_zero hcρ0 h1cwz_ne
  have hfrac1 : z / (1 - z) - w * z / (1 - w * z) = (z / (1 - z)) * ((1 - z) * ρ.val + z)⁻¹ := by
    have heq : (1 - z) * ρ.val + z = ρ.val * (1 - w * z) := by
      dsimp only [w, liOrb]; field_simp [hρ0]; ring
    have hw1 : (1 - w) * ρ.val = 1 := by dsimp only [w, liOrb]; field_simp [hρ0]; ring
    have hrhs : z / (1 - z) * (ρ.val * (1 - w * z))⁻¹ = z / ((1 - z) * (ρ.val * (1 - w * z))) := by
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    rw [heq, div_sub_div _ _ h1z_ne h1wz_ne, hrhs,
        div_eq_div_iff (mul_ne_zero h1z_ne h1wz_ne) (mul_ne_zero h1z_ne (mul_ne_zero hρ0 h1wz_ne))]
    calc (z * (1 - w * z) - (1 - z) * (w * z)) * ((1 - z) * (ρ.val * (1 - w * z)))
        = z * ((1 - w) * ρ.val) * ((1 - z) * (1 - w * z)) := by ring
      _ = z * ((1 - z) * (1 - w * z)) := by rw [hw1, mul_one]
  have hfrac2 : z / (1 - z) - starRingEnd ℂ w * z / (1 - starRingEnd ℂ w * z) =
      (z / (1 - z)) * ((1 - z) * starRingEnd ℂ ρ.val + z)⁻¹ := by
    have heq : (1 - z) * starRingEnd ℂ ρ.val + z =
        starRingEnd ℂ ρ.val * (1 - starRingEnd ℂ w * z) := by
      rw [hcw_eq]; unfold liOrb; field_simp [hcρ0]; ring
    have hcw1 : (1 - starRingEnd ℂ w) * starRingEnd ℂ ρ.val = 1 := by
      rw [hcw_eq]; unfold liOrb; field_simp [hcρ0]; ring
    have hrhs : z / (1 - z) * (starRingEnd ℂ ρ.val * (1 - starRingEnd ℂ w * z))⁻¹ =
        z / ((1 - z) * (starRingEnd ℂ ρ.val * (1 - starRingEnd ℂ w * z))) := by
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    rw [heq, div_sub_div _ _ h1z_ne h1cwz_ne, hrhs,
        div_eq_div_iff (mul_ne_zero h1z_ne h1cwz_ne) (mul_ne_zero h1z_ne (mul_ne_zero hcρ0 h1cwz_ne))]
    calc (z * (1 - starRingEnd ℂ w * z) - (1 - z) * (starRingEnd ℂ w * z)) *
            ((1 - z) * (starRingEnd ℂ ρ.val * (1 - starRingEnd ℂ w * z)))
        = z * ((1 - starRingEnd ℂ w) * starRingEnd ℂ ρ.val) *
            ((1 - z) * (1 - starRingEnd ℂ w * z)) := by ring
      _ = z * ((1 - z) * (1 - starRingEnd ℂ w * z)) := by rw [hcw1, mul_one]
  have hsum_eq : (zetaZeroOrder ρ.val : ℂ) / 2 *
      ((z / (1 - z) - w * z / (1 - w * z)) +
        (z / (1 - z) - starRingEnd ℂ w * z / (1 - starRingEnd ℂ w * z))) =
      liSpectralTerm ρ z := by
    rw [hfrac1, hfrac2]
    unfold liSpectralTerm
    ring
  rw [hsum_eq] at havg
  refine havg.congr_fun fun n => ?_
  dsimp only [exactLiTerm]
  have hre_id : ((1 - w ^ (n + 1)).re : ℂ) = ((1 - w ^ (n + 1)) + (1 - (starRingEnd ℂ w) ^ (n + 1))) / 2 := by
    have hc := Complex.add_conj (1 - w ^ (n + 1))
    rw [map_sub, map_one, map_pow] at hc
    rw [hc]; push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, hre_id]
  ring

/-- **Helper: Summability of `(n + 1)² * r^(n + 1)` for `0 ≤ r < 1`:** -/
theorem summable_succ_sq_mul_pow {r : ℝ} (hr_nn : 0 ≤ r) (hr_lt1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := by
  by_cases hr0 : r = 0
  · have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) = fun _ => (0 : ℝ) := by
      funext n
      rw [hr0, zero_pow (Nat.succ_ne_zero n), mul_zero]
    rw [hfun]
    exact summable_zero
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    let r2 : ℝ := (1 + r) / 2
    have hr2_pos : 0 < r2 := by dsimp [r2]; linarith
    have hr2_lt1 : r2 < 1 := by dsimp [r2]; linarith
    have hr_lt_r2 : r < r2 := by dsimp [r2]; linarith
    have hlog : 0 < Real.log (r2 / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_r2)
    let α : ℝ := Real.log (r2 / r) / 2
    have hα_pos : 0 < α := half_pos hlog
    refine ((summable_geometric_of_lt_one hr2_pos.le hr2_lt1).mul_left (α⁻¹ ^ 2 * r2)).of_nonneg_of_le
      (fun _ => by positivity) (fun n => ?_)
    have hlin : α * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (α * ((n + 1 : ℕ) : ℝ)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ α⁻¹ ^ 2 * (r2 / r) ^ (n + 1) := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ α⁻¹ * Real.exp (α * ((n + 1 : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hα_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at this
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have hexp_sq : (Real.exp (α * ((n + 1 : ℕ) : ℝ))) ^ 2 = (r2 / r) ^ (n + 1) := by
        rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (α * ((n + 1 : ℕ) : ℝ)) =
            Real.log (r2 / r) * ((n + 1 : ℕ) : ℝ) by dsimp [α]; push_cast; ring,
            Real.exp_mul, Real.exp_log (div_pos hr2_pos hr_pos), Real.rpow_natCast]
      calc ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ (α⁻¹ * Real.exp (α * ((n + 1 : ℕ) : ℝ))) ^ 2 := h2
        _ = α⁻¹ ^ 2 * (Real.exp (α * ((n + 1 : ℕ) : ℝ))) ^ 2 := mul_pow _ _ _
        _ = α⁻¹ ^ 2 * (r2 / r) ^ (n + 1) := by rw [hexp_sq]
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)
        ≤ (α⁻¹ ^ 2 * (r2 / r) ^ (n + 1)) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg hr_nn _)
      _ = α⁻¹ ^ 2 * r2 ^ (n + 1) := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hr_pos _).ne']
      _ = α⁻¹ ^ 2 * r2 * r2 ^ n := by rw [pow_succ']; ring

set_option maxHeartbeats 4000000 in
/-- **100% UNCONDITIONAL GENERATING-FUNCTION TO SPECTRAL-RESOLVENT IDENTITY ON `‖z‖ < 1 / R`:**
Whenever `1 ≤ R` is an upper bound on `‖liOrb ρ‖` for all `ρ : CriticalStripZero`, for every
`z : ℂ` with `‖z‖ < 1 / R`:
1. `Summable (fun n : ℕ => (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1))`
2. `liGeneratingSeries z = liSpectralSeries z`. -/
theorem summable_liProdTerm
    {R : ℝ} (hR1 : 1 ≤ R) (hR_bound : ∀ ρ : CriticalStripZero, ‖liOrb ρ.val‖ ≤ R)
    {z : ℂ} (hz : ‖z‖ < 1 / R) :
    Summable (fun p : ℕ × CriticalStripZero => (exactLiTerm (p.1 + 1) p.2 : ℂ) * z ^ (p.1 + 1)) := by
  classical
  have hR_pos : 0 < R := by linarith
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (div_le_one_of_le₀ hR1 hR_pos.le)
  -- Pick `q ∈ (‖z‖, 1)` so `‖z‖ / q < 1`, and cut off `‖ρ‖` at `M_cut := 1 / (q⁻¹ - 1)`
  let q : ℝ := (1 + ‖z‖) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith [norm_nonneg z]
  have hz_lt_q : ‖z‖ < q := by dsimp [q]; linarith
  have hq_lt_one : q < 1 := by dsimp [q]; linarith
  have hq_inv_gt : 1 < q⁻¹ := one_lt_inv₀ hq_pos |>.mpr hq_lt_one
  let r_ratio : ℝ := ‖z‖ / q
  have hr_nn : 0 ≤ r_ratio := div_nonneg (norm_nonneg z) hq_pos.le
  have hr_lt1 : r_ratio < 1 := (div_lt_one hq_pos).mpr hz_lt_q
  let M_cut : ℝ := 1 / (q⁻¹ - 1)
  have hM_pos : 0 < M_cut := div_pos zero_lt_one (by linarith)
  let N_cut : ℕ := Nat.floor M_cut + 2
  let F_core_C : Finset ℂ := (Finset.range N_cut).biUnion unitBandZeros
  -- Every `ρ : CriticalStripZero` with `‖ρ‖ < M_cut` has `ρ.val ∈ F_core_C`
  have hcore_cover : ∀ ρ : CriticalStripZero, ‖ρ.val‖ < M_cut → ρ.val ∈ F_core_C := by
    intro ρ hlt
    have him_lt : |ρ.val.im| < M_cut := lt_of_le_of_lt (Complex.abs_im_le_norm ρ.val) hlt
    have hlt_N : Nat.floor |ρ.val.im| < N_cut := by
      have h1 : (Nat.floor |ρ.val.im| : ℝ) ≤ |ρ.val.im| := Nat.floor_le (abs_nonneg _)
      have h2 : M_cut < (N_cut : ℝ) := by
        have := Nat.lt_floor_add_one M_cut
        dsimp [N_cut]; push_cast; linarith
      exact_mod_cast lt_of_le_of_lt h1 (lt_trans him_lt h2)
    refine Finset.mem_biUnion.mpr ⟨Nat.floor |ρ.val.im|, Finset.mem_range.mpr hlt_N, ?_⟩
    exact (mem_unitBandZeros_iff _ _).mpr
      ⟨ρ.property.1, ρ.property.2.1, Nat.floor_le (abs_nonneg _),
       Nat.lt_floor_add_one _, ρ.property.2.2⟩
  -- Prove absolute summability of the product family `F (n, ρ) = exactLiTerm (n + 1) ρ * z ^ (n + 1)`
  let F : ℕ × CriticalStripZero → ℂ := fun p =>
    (exactLiTerm (p.1 + 1) p.2 : ℂ) * z ^ (p.1 + 1)
  have hRz_lt1 : R * ‖z‖ < 1 := by
    have h := (lt_div_iff₀ hR_pos).mp hz
    linarith [mul_comm R ‖z‖]
  have hsum_geom_Rz : Summable (fun n : ℕ => (R * ‖z‖) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hRz_lt1).mul_left (R * ‖z‖)).congr fun n => by
      rw [pow_succ']
  have hsum_geom_z : Summable (fun n : ℕ => ‖z‖ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left ‖z‖).congr fun n => by
      rw [pow_succ']
  have hsum_n_sq_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r_ratio ^ (n + 1)) :=
    summable_succ_sq_mul_pow hr_nn hr_lt1
  -- Split `‖F (n, ρ)‖` into finite core (`ρ.val ∈ F_core_C`) and tail (`ρ.val ∉ F_core_C`)
  let A_core : ℕ × CriticalStripZero → ℝ := fun p =>
    if p.2.val ∈ F_core_C then (zetaZeroOrder p.2.val : ℝ) * (‖z‖ ^ (p.1 + 1) + (R * ‖z‖) ^ (p.1 + 1))
    else 0
  let A_tail : ℕ × CriticalStripZero → ℝ := fun p =>
    2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 * r_ratio ^ (p.1 + 1)) *
      ((zetaZeroOrder p.2.val : ℝ) * ‖p.2.val‖⁻¹ ^ 2)
  have hsum_core : Summable A_core := by
    let toCSZ : ↥F_core_C ↪ CriticalStripZero :=
      ⟨fun x => ⟨x.1, by
          rcases Finset.mem_biUnion.mp x.2 with ⟨k, _, hxk⟩
          rcases (mem_unitBandZeros_iff k x.1).mp hxk with ⟨h0, h1, _, _, hzx⟩
          exact ⟨h0, h1, hzx⟩⟩,
       fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun u : CriticalStripZero => u.1) h)⟩
    let coreFin : Finset CriticalStripZero := F_core_C.attach.map toCSZ
    have hcore_ind : ∀ ρ : CriticalStripZero, ρ.val ∈ F_core_C ↔ ρ ∈ coreFin := fun ρ => by
      constructor
      · intro h
        dsimp only [coreFin]
        rw [Finset.mem_map]
        exact ⟨⟨ρ.val, h⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro h
        dsimp only [coreFin] at h
        rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
        have hval : x.1 = ρ.val := congrArg (fun u : CriticalStripZero => u.1) hx
        rw [← hval]; exact x.2
    have hsum_ρ : Summable (fun ρ : CriticalStripZero =>
        if ρ.val ∈ F_core_C then (zetaZeroOrder ρ.val : ℝ) else 0) := by
      refine summable_of_ne_finset_zero (s := coreFin) fun ρ hρ => ?_
      simp only [show ρ.val ∉ F_core_C from fun h => hρ ((hcore_ind ρ).mp h), ↓reduceIte]
    have hprod := (hsum_geom_z.add hsum_geom_Rz).mul_of_nonneg hsum_ρ
      (fun _ => by positivity) (fun _ => by split_ifs <;> positivity)
    refine hprod.congr fun p => ?_
    dsimp only [A_core]
    split_ifs <;> ring
  have hsum_tail : Summable A_tail := by
    have hprod := (hsum_n_sq_r.mul_left 2).mul_of_nonneg summable_criticalStripZero_inv_norm_sq
      (fun _ => by positivity) (fun _ => by positivity)
    exact hprod
  have hF_norm_le : ∀ p : ℕ × CriticalStripZero, ‖F p‖ ≤ A_core p + A_tail p := fun ⟨n, ρ⟩ => by
    dsimp only [F, exactLiTerm, A_core, A_tail]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), norm_pow]
    by_cases hmem : ρ.val ∈ F_core_C
    · simp only [hmem, ↓reduceIte]
      have h1 : |(1 - (liOrb ρ.val) ^ (n + 1)).re| ≤ 1 + R ^ (n + 1) := by
        calc |(1 - (liOrb ρ.val) ^ (n + 1)).re|
            ≤ ‖1 - (liOrb ρ.val) ^ (n + 1)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(1 : ℂ)‖ + ‖(liOrb ρ.val) ^ (n + 1)‖ := norm_sub_le _ _
          _ = 1 + ‖liOrb ρ.val‖ ^ (n + 1) := by rw [norm_one, norm_pow]
          _ ≤ 1 + R ^ (n + 1) := by gcongr; exact hR_bound ρ
      have htail_nn : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * r_ratio ^ (n + 1)) *
          ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by positivity
      calc (zetaZeroOrder ρ.val : ℝ) * |(1 - (liOrb ρ.val) ^ (n + 1)).re| * ‖z‖ ^ (n + 1)
          ≤ (zetaZeroOrder ρ.val : ℝ) * (1 + R ^ (n + 1)) * ‖z‖ ^ (n + 1) := by gcongr
        _ = (zetaZeroOrder ρ.val : ℝ) * (‖z‖ ^ (n + 1) + (R * ‖z‖) ^ (n + 1)) := by
            rw [mul_pow]; ring
        _ ≤ _ := by linarith
    · simp only [hmem, ↓reduceIte, zero_add]
      have hge_M : M_cut ≤ ‖ρ.val‖ := not_lt.mp fun hlt => hmem (hcore_cover ρ hlt)
      have hinv_le : 1 + ‖ρ.val‖⁻¹ ≤ q⁻¹ := by
        have h1 : ‖ρ.val‖⁻¹ ≤ M_cut⁻¹ := inv_anti₀ hM_pos hge_M
        have h2 : M_cut⁻¹ = q⁻¹ - 1 := by dsimp [M_cut]; simp
        linarith
      have hbound := abs_re_one_sub_liOrb_pow_le ρ.property.1 ρ.property.2.1 (n + 1)
      have hm_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h1_le_inv : (1 : ℝ) ≤ q⁻¹ ^ (n + 1) := one_le_pow₀ hq_inv_gt.le
      have hcoef : ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + ‖ρ.val‖⁻¹) ^ (n + 1) ≤
          2 * ((n + 1 : ℕ) : ℝ) ^ 2 * q⁻¹ ^ (n + 1) := by
        have hpow_le : (1 + ‖ρ.val‖⁻¹) ^ (n + 1) ≤ q⁻¹ ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) hinv_le (n + 1)
        have hm_le_sq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hterm1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * q⁻¹ ^ (n + 1) := by
          calc ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * q⁻¹ ^ (n + 1) := by gcongr
        have hterm2 : ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + ‖ρ.val‖⁻¹) ^ (n + 1) ≤
            ((n + 1 : ℕ) : ℝ) ^ 2 * q⁻¹ ^ (n + 1) := by gcongr
        linarith
      have hr_pow : q⁻¹ ^ (n + 1) * ‖z‖ ^ (n + 1) = r_ratio ^ (n + 1) := by
        rw [← mul_pow]; dsimp only [r_ratio]; rw [div_eq_inv_mul]
      calc (zetaZeroOrder ρ.val : ℝ) * |(1 - (liOrb ρ.val) ^ (n + 1)).re| * ‖z‖ ^ (n + 1)
          ≤ (zetaZeroOrder ρ.val : ℝ) *
              ((((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + ‖ρ.val‖⁻¹) ^ (n + 1)) * ‖ρ.val‖⁻¹ ^ 2) *
              ‖z‖ ^ (n + 1) := by gcongr
        _ ≤ (zetaZeroOrder ρ.val : ℝ) *
              ((2 * ((n + 1 : ℕ) : ℝ) ^ 2 * q⁻¹ ^ (n + 1)) * ‖ρ.val‖⁻¹ ^ 2) *
              ‖z‖ ^ (n + 1) := by gcongr
        _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * (q⁻¹ ^ (n + 1) * ‖z‖ ^ (n + 1))) *
              ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by ring
        _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * r_ratio ^ (n + 1)) *
              ((zetaZeroOrder ρ.val : ℝ) * ‖ρ.val‖⁻¹ ^ 2) := by rw [hr_pow]
  have hF_sum : Summable F :=
    Summable.of_norm_bounded (hsum_core.add hsum_tail) hF_norm_le
  exact hF_sum

/-- **Fubini Swap for the Li Product Family:** -/
theorem liGenerating_swap {z : ℂ}
    (hF : Summable (fun p : ℕ × CriticalStripZero =>
      (exactLiTerm (p.1 + 1) p.2 : ℂ) * z ^ (p.1 + 1)))
    (hcol : ∀ ρ : CriticalStripZero,
      (∑' n : ℕ, (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) = liSpectralTerm ρ z) :
    Summable (fun n : ℕ => (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1)) ∧
    liGeneratingSeries z = liSpectralSeries z := by
  have hrow : ∀ n : ℕ, (∑' ρ : CriticalStripZero, (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) =
      (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1) := fun n => by
    rw [tsum_mul_right]
    congr 1
    unfold exactLiCoeff
    exact (Complex.ofRealCLM.hasSum (summable_exactLiTerm (n + 1)).hasSum).tsum_eq
  have hrow_sum : ∀ n : ℕ, Summable (fun ρ : CriticalStripZero =>
      (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) := fun n =>
    (Complex.ofRealCLM.summable (summable_exactLiTerm (n + 1))).mul_right _
  have hcol_sum : ∀ ρ : CriticalStripZero, Summable (fun n : ℕ =>
      (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) := fun ρ =>
    hF.comp_injective (i := fun n : ℕ => ((n, ρ) : ℕ × CriticalStripZero))
      (fun a b h => (Prod.mk.inj h).1)
  have hswap := Summable.tsum_comm'
    (f := fun (n : ℕ) (ρ : CriticalStripZero) => (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1))
    hF hrow_sum hcol_sum
  refine ⟨?_, ?_⟩
  · have hsum_outer : Summable (fun n : ℕ =>
        ∑' ρ : CriticalStripZero, (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1)) :=
      hF.prod
    exact hsum_outer.congr hrow
  · unfold liGeneratingSeries liSpectralSeries
    calc (∑' n : ℕ, (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1))
        = ∑' n : ℕ, ∑' ρ : CriticalStripZero, (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1) :=
          tsum_congr fun n => (hrow n).symm
      _ = ∑' ρ : CriticalStripZero, ∑' n : ℕ, (exactLiTerm (n + 1) ρ : ℂ) * z ^ (n + 1) :=
          hswap.symm
      _ = ∑' ρ : CriticalStripZero, liSpectralTerm ρ z := tsum_congr hcol

/-- **100% UNCONDITIONAL GENERATING-FUNCTION TO SPECTRAL-RESOLVENT IDENTITY ON `‖z‖ < 1 / R`:** -/
theorem liGeneratingSeries_eq_liSpectralSeries
    {R : ℝ} (hR1 : 1 ≤ R) (hR_bound : ∀ ρ : CriticalStripZero, ‖liOrb ρ.val‖ ≤ R)
    {z : ℂ} (hz : ‖z‖ < 1 / R) :
    Summable (fun n : ℕ => (exactLiCoeff (n + 1) : ℂ) * z ^ (n + 1)) ∧
    liGeneratingSeries z = liSpectralSeries z := by
  have hR_pos : 0 < R := by linarith
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (div_le_one_of_le₀ hR1 hR_pos.le)
  have hRz_lt1 : R * ‖z‖ < 1 := by
    have h := (lt_div_iff₀ hR_pos).mp hz
    linarith [mul_comm R ‖z‖]
  refine liGenerating_swap (summable_liProdTerm hR1 hR_bound hz) (fun ρ => ?_)
  have hzw : ‖liOrb ρ.val * z‖ < 1 := by
    rw [norm_mul]
    calc ‖liOrb ρ.val‖ * ‖z‖ ≤ R * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hR_bound ρ) (norm_nonneg z)
      _ < 1 := hRz_lt1
  exact (hasSum_exactLiTerm_geom hz1 hzw).tsum_eq

end GeometricSingularityLoop
