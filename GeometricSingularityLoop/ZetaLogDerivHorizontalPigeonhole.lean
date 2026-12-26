module

public import Mathlib.Data.Fintype.Pigeonhole
public import GeometricSingularityLoop.ZetaLogDerivDirichletVerticalBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Unconditional Real Pigeonhole Gap Lemma on `[T, T + 1]`:**
For any `T : ℝ` and any finite set `S : Finset ℝ`, there exists `t ∈ Icc T (T + 1)`
at distance at least `1 / (2 * (S.card + 1))` from every point of `S`. -/
theorem exists_pigeonhole_gap_in_unit_interval (T : ℝ) (S : Finset ℝ) :
    ∃ t ∈ Icc T (T + 1),
      ∀ γ ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |t - γ| := by
  let N : ℕ := S.card + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let mid : Fin N → ℝ := fun j => T + ((j.val : ℝ) + 1 / 2) / (N : ℝ)
  have hmid_mem : ∀ j : Fin N, mid j ∈ Icc T (T + 1) := by
    intro j
    have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hj_le : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    constructor
    · dsimp only [mid]
      have : 0 ≤ ((j.val : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      linarith
    · dsimp only [mid]
      have hdiv : ((j.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        linarith
      linarith
  by_contra hnone
  push Not at hnone
  -- Every midpoint `mid j` has a witness `γ ∈ S` strictly within `1 / (2 * N)`.
  have hwit : ∀ j : Fin N, ∃ γ : S, |mid j - (γ : ℝ)| < 1 / (2 * (N : ℝ)) := by
    intro j
    obtain ⟨γ, hγ_mem, hγ_lt⟩ := hnone (mid j) (hmid_mem j)
    refine ⟨⟨γ, hγ_mem⟩, ?_⟩
    simpa [N, Nat.cast_add, Nat.cast_one] using hγ_lt
  choose f hf using hwit
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 : |mid j₁ - (f j₁ : ℝ)| < 1 / (2 * (N : ℝ)) := hf j₁
    have h2 : |mid j₂ - (f j₁ : ℝ)| < 1 / (2 * (N : ℝ)) := by rw [heq]; exact hf j₂
    have hdist : |mid j₁ - mid j₂| < 1 / (N : ℝ) := by
      have htri : |mid j₁ - mid j₂| ≤ |mid j₁ - (f j₁ : ℝ)| + |mid j₂ - (f j₁ : ℝ)| := by
        calc |mid j₁ - mid j₂|
            = |(mid j₁ - (f j₁ : ℝ)) - (mid j₂ - (f j₁ : ℝ))| := by ring_nf
          _ ≤ |mid j₁ - (f j₁ : ℝ)| + |mid j₂ - (f j₁ : ℝ)| := abs_sub _ _
      have hhalf : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by
        field_simp [hN_pos.ne']
        ring
      linarith
    have hdiff : mid j₁ - mid j₂ = ((j₁.val : ℝ) - (j₂.val : ℝ)) / (N : ℝ) := by
      dsimp only [mid]; ring
    rw [hdiff, abs_div, abs_of_pos hN_pos, div_lt_div_iff_of_pos_right hN_pos] at hdist
    have hnat : j₁.val = j₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)] at hdist
        linarith
      · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)] at hdist
        linarith
    exact Fin.ext hnat
  have hcard : Fintype.card (Fin N) ≤ Fintype.card S := Fintype.card_le_of_injective f hf_inj
  simp [N] at hcard

/-- **Pointwise Pole Bound From Vertical Distance (`δ ≤ |t - ρ.im| → ‖(x + it - ρ)⁻¹‖ ≤ δ⁻¹`):** -/
theorem norm_inv_sub_le_of_im_gap
    {x t δ : ℝ} {ρ : ℂ} (hδ : 0 < δ) (hgap : δ ≤ |t - ρ.im|) :
    ‖((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]
  have him : |t - ρ.im| ≤ ‖(x : ℂ) + (t : ℝ) * Complex.I - ρ‖ := by
    have heq : ((x : ℂ) + (t : ℝ) * Complex.I - ρ).im = t - ρ.im := by simp
    rw [← heq]
    exact Complex.abs_im_le_norm _
  exact inv_anti₀ hδ (le_trans hgap him)

/-- **Uniform Horizontal Pole-Sum Bound via Pigeonhole Height Selection:**
For any `T : ℝ` and any finite set `Z : Finset ℂ`, there exists `t ∈ Icc T (T + 1)`
such that for EVERY `x : ℝ`,
`‖∑ ρ ∈ Z, (x + i t - ρ)⁻¹‖ ≤ 2 * Z.card * (Z.card + 1)`. -/
theorem exists_horizontal_pole_sum_bound (T : ℝ) (Z : Finset ℂ) :
    ∃ t ∈ Icc T (T + 1), ∀ x : ℝ,
      ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤
        2 * (Z.card : ℝ) * ((Z.card : ℝ) + 1) := by
  classical
  let S : Finset ℝ := Z.image Complex.im
  obtain ⟨t, ht_mem, ht_gap⟩ := exists_pigeonhole_gap_in_unit_interval T S
  refine ⟨t, ht_mem, fun x => ?_⟩
  have hS_le : (S.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hδ_pos : 0 < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
  calc ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖
      ≤ ∑ ρ ∈ Z, ‖((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _ρ ∈ Z, (2 * ((S.card : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hgap := ht_gap ρ.im (Finset.mem_image_of_mem Complex.im hρ)
        have hinv := norm_inv_sub_le_of_im_gap (x := x) hδ_pos hgap
        simpa [one_div] using hinv
    _ = (Z.card : ℝ) * (2 * ((S.card : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Z.card : ℝ) * (2 * ((Z.card : ℝ) + 1)) := by
        gcongr
    _ = 2 * (Z.card : ℝ) * ((Z.card : ℝ) + 1) := by ring

/-- **Classical Titchmarsh / Davenport Horizontal `O(log² T)` Bound from Hadamard Partial Fraction:**
Given local zero-count bound `Z.card ≤ A * log T` and Hadamard partial-fraction remainder
`‖(ζ'/ζ)(x + it) - ∑_{ρ ∈ Z} (x + it - ρ)⁻¹‖ ≤ B * log T` on `[x_L, x_R] × [T, T + 1]`
with `Real.exp 1 ≤ T`, there exists a zero-avoiding contour height `t ∈ [T, T + 1]`
satisfying the exact `hzeta_top` inequality:
`∀ x ∈ [x_L, x_R], ‖zetaLogDeriv (x + i t)‖ ≤ (2 * A ^ 2 + 2 * A + B) * Real.log t ^ 2`. -/
theorem exists_horizontal_log_sq_bound_of_hadamard_partial_fraction
    {x_L x_R T A B : ℝ} (hT : Real.exp 1 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Z : Finset ℂ) (hcard : (Z.card : ℝ) ≤ A * Real.log T)
    (hpf : ∀ t ∈ Icc T (T + 1), ∀ x ∈ Icc x_L x_R,
      ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
          ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤ B * Real.log T) :
    ∃ t ∈ Icc T (T + 1),
      ∀ x ∈ Icc x_L x_R,
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤
          (2 * A ^ 2 + 2 * A + B) * Real.log t ^ 2 := by
  obtain ⟨t, ht_mem, ht_sum⟩ := exists_horizontal_pole_sum_bound T Z
  refine ⟨t, ht_mem, fun x hx => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at this
  have hlogT_le_logt : Real.log T ≤ Real.log t :=
    Real.log_le_log hT_pos ht_mem.1
  have hlogt_ge1 : 1 ≤ Real.log t := le_trans hlogT_ge1 hlogT_le_logt
  have hcard_le : (Z.card : ℝ) ≤ A * Real.log t :=
    le_trans hcard (mul_le_mul_of_nonneg_left hlogT_le_logt hA)
  have htri :
      ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
            ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ +
          ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ := by
    calc ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖
        = ‖(zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
              ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹) +
            ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hrem : ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
      ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤ B * Real.log t :=
    le_trans (hpf t ht_mem x hx) (mul_le_mul_of_nonneg_left hlogT_le_logt hB)
  have hsum_le : ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤
      2 * (A * Real.log t) * (A * Real.log t + 1) := by
    refine le_trans (ht_sum x) ?_
    have hz_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
    have hA_nn : 0 ≤ A * Real.log t := mul_nonneg hA (by linarith)
    nlinarith
  have hlog_le_sq : Real.log t ≤ Real.log t ^ 2 := by nlinarith
  calc ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖
      ≤ B * Real.log t + 2 * (A * Real.log t) * (A * Real.log t + 1) := by linarith
    _ = 2 * A ^ 2 * Real.log t ^ 2 + (2 * A + B) * Real.log t := by ring
    _ ≤ 2 * A ^ 2 * Real.log t ^ 2 + (2 * A + B) * Real.log t ^ 2 := by
        have hcoeff : 0 ≤ 2 * A + B := by linarith
        nlinarith
    _ = (2 * A ^ 2 + 2 * A + B) * Real.log t ^ 2 := by ring

/-- **Hadamard Local Partial-Fraction Package on Uniform Width `σ₀ > 1/2`:**
Packages the classical Riemann–von Mangoldt local zero count `O(log T)` and Hadamard
partial-fraction remainder `O(log T)` on `[1/2 - σ₀, 1/2 + σ₀] × [T, T + 1]`. -/
structure HadamardLocalPartialFractionCert (σ₀ : ℝ) where
  hσ₀ : 1 / 2 < σ₀
  A : ℝ
  B : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  localZeros : ℝ → Finset ℂ
  card_le : ∀ T : ℝ, Real.exp 1 ≤ T → ((localZeros T).card : ℝ) ≤ A * Real.log T
  partial_fraction_rem :
    ∀ T : ℝ, Real.exp 1 ≤ T →
      ∀ t ∈ Icc T (T + 1), ∀ x ∈ Icc (1 / 2 - σ₀) (1 / 2 + σ₀),
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
            ∑ ρ ∈ localZeros T, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤ B * Real.log T

/-- **Unconditional Contour Box Sequence With `hσ_const`, `hT_lim`, and `hzeta_top` Discharged:**
From any `HadamardLocalPartialFractionCert σ₀`, constructs an explicit sequence
`box : ℕ → GuinandWeilBox` satisfying `(box k).σ₀ = σ₀`, `(box k).T → +∞`, and
`‖(ζ'/ζ)(x + i(box k).T)‖ ≤ (2 A² + 2 A + B) * (log (box k).T)²` on `[leftRe, rightRe]`. -/
theorem exists_box_sequence_with_top_bound
    {σ₀ : ℝ} (cert : HadamardLocalPartialFractionCert σ₀) :
    ∃ box : ℕ → GuinandWeilBox,
      (∀ k : ℕ, (box k).σ₀ = (box 0).σ₀) ∧
      Tendsto (fun k : ℕ => (box k).T) atTop atTop ∧
      (∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
        ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
          (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log (box k).T ^ 2) := by
  have hstep : ∀ k : ℕ, ∃ t ∈ Icc (Real.exp 1 + (k : ℝ)) (Real.exp 1 + (k : ℝ) + 1),
      ∀ x ∈ Icc (1 / 2 - σ₀) (1 / 2 + σ₀),
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤
          (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log t ^ 2 := by
    intro k
    have hTk : Real.exp 1 ≤ Real.exp 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact exists_horizontal_log_sq_bound_of_hadamard_partial_fraction hTk cert.hA cert.hB
      (cert.localZeros (Real.exp 1 + (k : ℝ)))
      (cert.card_le _ hTk)
      (cert.partial_fraction_rem _ hTk)
  choose Tseq hTmem hTbound using hstep
  let box : ℕ → GuinandWeilBox := fun k =>
    { σ₀ := σ₀
      T := Tseq k
      hσ₀ := cert.hσ₀
      hT := lt_of_lt_of_le (by linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k]) (hTmem k).1 }
  refine ⟨box, fun _ => rfl, ?_, fun k x hx => hTbound k x hx⟩
  refine tendsto_atTop_mono (fun k => (hTmem k).1) ?_
  exact Filter.tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_natCast_atTop_atTop

/-- **Reduced Constructor for `PaleyWienerContourSequence` Discharging `hσ_const`, `hT_lim`,
`hzeta_bot`, and `hzeta_top`:**
Given a `HadamardLocalPartialFractionCert σ₀`, requires ONLY the zero-enclosure and
vertical/Cauchy residue identities along the constructed pigeonhole box sequence! -/
noncomputable def mkPaleyWienerContourSequenceFromHadamard
    {σ₀ : ℝ} (cert : HadamardLocalPartialFractionCert σ₀)
    (box : ℕ → GuinandWeilBox)
    (hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀)
    (hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop)
    (hzeta_top : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
        (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log (box k).T ^ 2)
    (zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (box k))
    (h_cauchy_residue :
      ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilRectIntegral (box k) (weilZetaContourIntegrand pw) =
          finiteZeroSpectralSum pw.f (zeroSet k).zeros -
            (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f))
    (h_vertical_trace :
      ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral (box k) (weilZetaContourIntegrand pw) =
          2 * finiteZeroSpectralSum pw.f (zeroSet k).zeros -
            2 * (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)) :
    PaleyWienerContourSequence :=
  mkPaleyWienerContourSequenceFromTop
    box hσ_const hT_lim zeroSet h_cauchy_residue h_vertical_trace
    (2 * cert.A ^ 2 + 2 * cert.A + cert.B)
    (by have := cert.hA; have := cert.hB; positivity)
    hzeta_top

end GeometricSingularityLoop
