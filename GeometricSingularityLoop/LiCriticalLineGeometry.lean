module

public import GeometricSingularityLoop.LiConverseGeometry
public import GeometricSingularityLoop.ZetaFunctionalBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Exact Critical-Line Sphere Identity (`‖ρ - 1‖ = ‖ρ‖ ↔ ρ.re = 1/2`):** -/
theorem norm_sub_one_eq_norm_iff_re_eq_half (ρ : ℂ) :
    ‖ρ - 1‖ = ‖ρ‖ ↔ ρ.re = 1 / 2 := by
  have hsq : ‖ρ - 1‖ = ‖ρ‖ ↔ Complex.normSq (ρ - 1) = Complex.normSq ρ := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact (sq_eq_sq₀ (norm_nonneg (ρ - 1)) (norm_nonneg ρ)).symm
  rw [hsq]
  have hid := normSq_sub_one_sub_normSq ρ
  constructor <;> intro h <;> linarith

/-- **Unit-Circle Cayley Equivalence (`‖1 - 1 / ρ‖ = 1 ↔ ρ.re = 1/2` for `ρ ≠ 0`):** -/
theorem norm_liCayleyCoordinate_eq_one_iff_re_eq_half
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liCayleyCoordinate ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  rw [liCayleyCoordinate_eq_div hρ, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hρ)]
  exact norm_sub_one_eq_norm_iff_re_eq_half ρ

/-- **Paired Critical-Strip Disk Bound (`‖1 - 1/ρ‖ ≤ 1 ∧ ‖1 - 1/(1 - ρ)‖ ≤ 1 ↔ ρ.re = 1/2`):** -/
theorem paired_disk_bound_iff_re_eq_half (ρ : ℂ) :
    (‖ρ - 1‖ ≤ ‖ρ‖ ∧ ‖(1 - ρ) - 1‖ ≤ ‖1 - ρ‖) ↔ ρ.re = 1 / 2 := by
  rw [norm_sub_one_le_norm_iff_half_le_re ρ, norm_sub_one_le_norm_iff_half_le_re (1 - ρ)]
  simp only [sub_re, one_re]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- **Critical-Strip Zero Cayley Unit-Circle Characterization (Argument-Free):** -/
theorem critical_strip_zeta_zero_cayley_unit_circle_iff
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (_hz : riemannZeta ρ = 0) :
    ‖liCayleyCoordinate ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  obtain ⟨hρ_ne, _⟩ := critical_strip_ne_zero_and_ne_one h0 h1
  exact norm_liCayleyCoordinate_eq_one_iff_re_eq_half hρ_ne

/-- **Unit-Disk Power Positivity (`‖w‖ ≤ 1 → 0 ≤ (1 - w ^ n).re`):** -/
theorem unit_disk_one_sub_pow_re_nonneg
    {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    0 ≤ (1 - w ^ n).re := by
  have hpow : ‖w ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) hw
  have hre : (w ^ n).re ≤ 1 :=
    (Complex.re_le_norm (w ^ n)).trans hpow
  simp only [sub_re, one_re]
  linarith

/-- **Forward Li Term Positivity (`1/2 ≤ ρ.re → 0 ≤ (liZeroTerm n ρ).re`):** -/
theorem re_liZeroTerm_nonneg_of_half_le_re
    {ρ : ℂ} (hρ_ne : ρ ≠ 0) (hre : 1 / 2 ≤ ρ.re) (n : ℕ) :
    0 ≤ (liZeroTerm n ρ).re := by
  unfold liZeroTerm
  apply unit_disk_one_sub_pow_re_nonneg
  rw [liCayleyCoordinate_eq_div hρ_ne, norm_div]
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  rw [div_le_one hnorm_pos]
  exact (norm_sub_one_le_norm_iff_half_le_re ρ).mpr hre

/-- **Strict Half-Plane Sphere Inequality (`ρ.re < 1/2 ↔ ‖ρ‖ < ‖ρ - 1‖`):** -/
theorem norm_lt_norm_sub_one_iff_re_lt_half (ρ : ℂ) :
    ‖ρ‖ < ‖ρ - 1‖ ↔ ρ.re < 1 / 2 := by
  have hsq : ‖ρ‖ < ‖ρ - 1‖ ↔ Complex.normSq ρ < Complex.normSq (ρ - 1) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact (sq_lt_sq₀ (norm_nonneg ρ) (norm_nonneg (ρ - 1))).symm
  rw [hsq]
  have hid := normSq_sub_one_sub_normSq ρ
  constructor <;> intro h <;> linarith

/-- **Off-Line Cayley Disk Escape (`0 < ρ.re → ρ.re < 1/2 → 1 < ‖liCayleyCoordinate ρ‖`):** -/
theorem one_lt_norm_liCayleyCoordinate_of_re_lt_half
    {ρ : ℂ} (h0 : 0 < ρ.re) (hlt : ρ.re < 1 / 2) :
    1 < ‖liCayleyCoordinate ρ‖ := by
  obtain ⟨hρ_ne, _⟩ := critical_strip_ne_zero_and_ne_one h0 (by linarith)
  rw [liCayleyCoordinate_eq_div hρ_ne, norm_div]
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  rw [one_lt_div hnorm_pos]
  exact (norm_lt_norm_sub_one_iff_re_lt_half ρ).mpr hlt

/-- **Paired Off-Line Zero Escape (`ρ.re ≠ 1/2 → ∃ ρ*, ζ(ρ*) = 0 ∧ 1 < ‖w(ρ*)‖`):** -/
theorem paired_cayley_escape_of_re_ne_half
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0)
    (hne : ρ.re ≠ 1 / 2) :
    ∃ ρ_star : ℂ,
      0 < ρ_star.re ∧ ρ_star.re < 1 ∧ riemannZeta ρ_star = 0 ∧
        1 < ‖liCayleyCoordinate ρ_star‖ := by
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exact ⟨ρ, h0, h1, hz, one_lt_norm_liCayleyCoordinate_of_re_lt_half h0 hlt⟩
  · exact absurd heq hne
  · refine ⟨1 - ρ, ?_, ?_, riemannZeta_critical_strip_zero_symm h0 h1 hz, ?_⟩
    · simp; linarith
    · simp; linarith
    · apply one_lt_norm_liCayleyCoordinate_of_re_lt_half
      · simp; linarith
      · simp; linarith

/-- **Exponential Radial Escape of Off-Line Cayley Powers (`‖w(ρ*)‖^n → ∞`):**
Proves unconditionally via `tendsto_pow_atTop_atTop_of_one_lt` that for any
off-line zero `ρ*` with `1 < ‖liCayleyCoordinate ρ*‖`, the radial modulus
`‖(liCayleyCoordinate ρ*) ^ n‖` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_norm_liCayleyCoordinate_pow_atTop
    {ρ_star : ℂ} (hw : 1 < ‖liCayleyCoordinate ρ_star‖) :
    Filter.Tendsto
      (fun n : ℕ => ‖(liCayleyCoordinate ρ_star) ^ n‖)
      Filter.atTop
      Filter.atTop := by
  have h_eq :
      (fun n : ℕ => ‖(liCayleyCoordinate ρ_star) ^ n‖) =
      (fun n : ℕ => ‖liCayleyCoordinate ρ_star‖ ^ n) := by
    ext n
    exact norm_pow _ n
  rw [h_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt hw

/-- **Arbitrary Radial Growth at Orders `n ≥ 1` (`∀ B : ℝ, ∃ n ≥ 1, B < ‖w(ρ*)^n‖`):**
Extracts an explicit order `n ≥ 1` exceeding any real threshold `B : ℝ`
whenever a critical-strip zero `ρ` lies off the critical line `Re(ρ) ≠ 1/2`. -/
theorem exists_order_ge_one_norm_pow_gt_of_re_ne_half
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0)
    (hne : ρ.re ≠ 1 / 2) (B : ℝ) :
    ∃ ρ_star : ℂ,
      0 < ρ_star.re ∧ ρ_star.re < 1 ∧ riemannZeta ρ_star = 0 ∧
        ∃ n : ℕ, 1 ≤ n ∧ B < ‖(liCayleyCoordinate ρ_star) ^ n‖ := by
  obtain ⟨ρ_star, h0', h1', hz', hw⟩ :=
    paired_cayley_escape_of_re_ne_half h0 h1 hz hne
  refine ⟨ρ_star, h0', h1', hz', ?_⟩
  have htend := tendsto_norm_liCayleyCoordinate_pow_atTop hw
  rw [Filter.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (max B 0 + 1))
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hge := hN (max N 1) (le_max_left N 1)
  have hmax : B < max B 0 + 1 := by
    have : B ≤ max B 0 := le_max_left B 0
    linarith
  linarith

end GeometricSingularityLoop
