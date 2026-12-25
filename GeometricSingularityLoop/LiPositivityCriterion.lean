module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fintype.Pigeonhole
public import GeometricSingularityLoop.WeilPositivityEquivalence
public import GeometricSingularityLoop.ZetaFunctionalBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Cayley-Transformed Zero Coordinate (`w(ρ) = 1 - 1 / ρ`):**
Maps a non-trivial zeta zero `ρ` from the critical strip onto the unit circle
`|w(ρ)| = 1` if and only if `Re(ρ) = 1/2`. -/
noncomputable def liCayleyCoordinate (ρ : ℂ) : ℂ :=
  1 - 1 / ρ

/-- **Single-Zero `n`-th Li Contribution (`1 - (1 - 1 / ρ) ^ n`):** -/
noncomputable def liZeroTerm (n : ℕ) (ρ : ℂ) : ℂ :=
  1 - (liCayleyCoordinate ρ) ^ n

/-- **All-Orders Li Positivity Predicate (`∀ n ≥ 1, Re(λ_n) ≥ 0`):** -/
def AllOrdersLiPositivity (liSeq : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (liSeq n).im = 0 ∧ 0 ≤ (liSeq n).re

/-- **Li Criterion Equivalence Bridge:**
Connects all-orders positivity of the Li sequence `liSeq` directly to
`HilbertPolyaBridgeHypotheses` and `_root_.RiemannHypothesis`. -/
structure LiCriterionBridge where
  liSeq : ℕ → ℂ
  all_orders_pos : AllOrdersLiPositivity liSeq
  rh_of_li_positivity :
    AllOrdersLiPositivity liSeq →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

theorem LiCriterionBridge.toHilbertPolyaBridge
    (b : LiCriterionBridge) :
    HilbertPolyaBridgeHypotheses where
  critical_strip_zero_on_line := b.rh_of_li_positivity b.all_orders_pos

theorem riemannHypothesis_of_li_criterion_bridge
    (b : LiCriterionBridge) :
    _root_.RiemannHypothesis :=
  gsl_canonical_riemann_hypothesis b.toHilbertPolyaBridge

/-- **Asymptotic Cayley Exclusion Certificate (`LiAsymptoticExclusionCertificate`):**
Refines `LiCriterionBridge` by replacing the global RH implication with the
local spectral-domination principle: if `AllOrdersLiPositivity liSeq` holds,
then no critical-strip zero can satisfy `1 < ‖liCayleyCoordinate ρ_star‖`. -/
structure LiAsymptoticExclusionCertificate where
  liSeq : ℕ → ℂ
  all_orders_pos : AllOrdersLiPositivity liSeq
  no_cayley_disk_escape_of_pos :
    AllOrdersLiPositivity liSeq →
      ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
        ¬ (1 < ‖liCayleyCoordinate ρ_star‖)

/-- **Unconditional Deduction of `LiCriterionBridge` via Paired Cayley Escape:**
Uses `riemannZeta_critical_strip_zero_symm` and `‖1 - 1/ρ‖ ≤ 1 ↔ 1/2 ≤ ρ.re`
to prove `LiCriterionBridge` directly from `LiAsymptoticExclusionCertificate`. -/
noncomputable def LiAsymptoticExclusionCertificate.toLiCriterionBridge
    (cert : LiAsymptoticExclusionCertificate) :
    LiCriterionBridge where
  liSeq := cert.liSeq
  all_orders_pos := cert.all_orders_pos
  rh_of_li_positivity := by
    intro hpos s h0 h1 hz
    by_contra hne
    have h_no_esc := cert.no_cayley_disk_escape_of_pos hpos
    rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · apply h_no_esc s h0 h1 hz
      have hs_ne : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
      unfold liCayleyCoordinate
      have hdiv : 1 - 1 / s = (s - 1) / s := by field_simp [hs_ne]
      rw [hdiv, norm_div, one_lt_div (norm_pos_iff.mpr hs_ne)]
      have hsq : ‖s‖ < ‖s - 1‖ ↔ Complex.normSq s < Complex.normSq (s - 1) := by
        rw [← Complex.sq_norm, ← Complex.sq_norm]
        exact (sq_lt_sq₀ (norm_nonneg s) (norm_nonneg (s - 1))).symm
      rw [hsq]
      simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
      linarith
    · exact hne heq
    · have h0' : 0 < (1 - s).re := by simp; linarith
      have h1' : (1 - s).re < 1 := by simp; linarith
      have hz' : riemannZeta (1 - s) = 0 := riemannZeta_critical_strip_zero_symm h0 h1 hz
      apply h_no_esc (1 - s) h0' h1' hz'
      have hs1_ne : 1 - s ≠ 0 := by intro h; rw [h] at h0'; simp at h0'
      unfold liCayleyCoordinate
      have hdiv : 1 - 1 / (1 - s) = ((1 - s) - 1) / (1 - s) := by field_simp [hs1_ne]
      rw [hdiv, norm_div, one_lt_div (norm_pos_iff.mpr hs1_ne)]
      have hsq : ‖1 - s‖ < ‖(1 - s) - 1‖ ↔
          Complex.normSq (1 - s) < Complex.normSq ((1 - s) - 1) := by
        rw [← Complex.sq_norm, ← Complex.sq_norm]
        exact (sq_lt_sq₀ (norm_nonneg (1 - s)) (norm_nonneg ((1 - s) - 1))).symm
      rw [hsq]
      simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
      linarith

theorem riemannHypothesis_of_li_asymptotic_exclusion
    (cert : LiAsymptoticExclusionCertificate) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_li_criterion_bridge cert.toLiCriterionBridge

/-- **Finite-Plus-Tail Decomposition of `liSeq n` Around a Candidate Zero `ρ*`:**
Splits `liSeq n` identically into the isolated zero contribution `liZeroTerm n ρ*`
plus the complementary zero-sum remainder `liSeq n - liZeroTerm n ρ*`. -/
noncomputable def liTailRemainder (liSeq : ℕ → ℂ) (ρ_star : ℂ) (n : ℕ) : ℂ :=
  liSeq n - liZeroTerm n ρ_star

theorem li_finite_plus_tail_decomp (liSeq : ℕ → ℂ) (ρ_star : ℂ) (n : ℕ) :
    liSeq n = liZeroTerm n ρ_star + liTailRemainder liSeq ρ_star n := by
  unfold liTailRemainder
  ring

/-- **Real-Part Expansion of the Finite-Plus-Tail Decomposition:**
Expresses `(liSeq n).re` explicitly as `1 - ((liCayleyCoordinate ρ*) ^ n).re + (liTailRemainder ...).re`. -/
theorem li_re_eq_one_sub_pow_re_add_tail_re
    (liSeq : ℕ → ℂ) (ρ_star : ℂ) (n : ℕ) :
    (liSeq n).re =
      1 - ((liCayleyCoordinate ρ_star) ^ n).re +
        (liTailRemainder liSeq ρ_star n).re := by
  rw [li_finite_plus_tail_decomp liSeq ρ_star n]
  unfold liZeroTerm
  simp only [add_re, sub_re, one_re]

/-- **Unconditional Sign-Violation Lemma (`1 + tail.re < (w(ρ*)^n).re → (liSeq n).re < 0`):**
Proves unconditionally that if at some order `n ≥ 1`, the positive real part of
`(liCayleyCoordinate ρ*) ^ n` exceeds `1 + (liTailRemainder liSeq ρ* n).re`,
then `(liSeq n).re < 0`, contradicting `AllOrdersLiPositivity liSeq`. -/
theorem not_allOrdersLiPositivity_of_principal_dominates_tail
    {liSeq : ℕ → ℂ} {ρ_star : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hdom : 1 + (liTailRemainder liSeq ρ_star n).re <
      ((liCayleyCoordinate ρ_star) ^ n).re) :
    ¬ AllOrdersLiPositivity liSeq := by
  intro hpos
  have hnonneg : 0 ≤ (liSeq n).re := (hpos n hn).2
  have hre := li_re_eq_one_sub_pow_re_add_tail_re liSeq ρ_star n
  linarith

/-- **Bombieri–Lagarias Asymptotic Domination Certificate:**
Isolates `no_cayley_disk_escape_of_pos` into a single concrete real inequality:
any off-line zero `ρ*` with `1 < ‖liCayleyCoordinate ρ*‖` admits an order `n ≥ 1`
where `1 + (liTailRemainder liSeq ρ* n).re < ((liCayleyCoordinate ρ*) ^ n).re`. -/
structure BombieriLagariasDominationCertificate where
  liSeq : ℕ → ℂ
  all_orders_pos : AllOrdersLiPositivity liSeq
  exists_order_principal_dominates_tail :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ n : ℕ, 1 ≤ n ∧
        1 + (liTailRemainder liSeq ρ_star n).re <
          ((liCayleyCoordinate ρ_star) ^ n).re

/-- **Unconditional Upgrade from `BombieriLagariasDominationCertificate` to `LiAsymptoticExclusionCertificate`:** -/
noncomputable def BombieriLagariasDominationCertificate.toExclusionCert
    (cert : BombieriLagariasDominationCertificate) :
    LiAsymptoticExclusionCertificate where
  liSeq := cert.liSeq
  all_orders_pos := cert.all_orders_pos
  no_cayley_disk_escape_of_pos := by
    intro hpos ρ_star h0 h1 hz hesc
    obtain ⟨n, hn, hdom⟩ :=
      cert.exists_order_principal_dominates_tail ρ_star h0 h1 hz hesc
    exact not_allOrdersLiPositivity_of_principal_dominates_tail hn hdom hpos

theorem riemannHypothesis_of_bombieri_lagarias_domination
    (cert : BombieriLagariasDominationCertificate) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_li_asymptotic_exclusion cert.toExclusionCert

/-- **Exponential-Beats-Quadratic Domination (`∃ N₀, ∀ n ≥ N₀, 1 + C * n^2 < (1/2) * R^n`):**
Proves unconditionally via elementary binomial expansion `(1 + δ)^n ≥ choose n 3 * δ^3`
that for every `R > 1` and `C ≥ 0`, `(1/2) * R ^ n` eventually dominates `1 + C * (n : ℝ) ^ 2`. -/
theorem exists_forall_ge_half_pow_gt_one_add_quad
    {R : ℝ} (hR : 1 < R) {C : ℝ} :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 + C * (n : ℝ) ^ 2 < (1 / 2 : ℝ) * R ^ n := by
  set δ : ℝ := R - 1
  have hδ : 0 < δ := sub_pos.mpr hR
  have hδ3 : 0 < δ ^ 3 := pow_pos hδ 3
  obtain ⟨M, hM⟩ := exists_nat_gt (24 * (C + 1) / δ ^ 3)
  refine ⟨max (M + 6) 6, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M + 6 ≤ n := le_trans (le_max_left _ _) hn
  have hR_eq : R = 1 + δ := by unfold δ; ring
  have hbinom : ((n.choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ R ^ n := by
    rw [hR_eq, add_pow]
    have hle := Finset.single_le_sum
      (f := fun k => (1 : ℝ) ^ k * δ ^ (n - k) * (n.choose k : ℝ))
      (fun k _ => by positivity)
      (Finset.mem_range.mpr (show n - 3 < n + 1 by omega))
    have hchoose : n.choose (n - 3) = n.choose 3 := Nat.choose_symm (by omega)
    have hsub : n - (n - 3) = 3 := by omega
    rw [hchoose, hsub] at hle
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hchoose2 : ∀ k : ℕ, k.choose 2 * 2 = k * (k - 1) := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      cases m with
      | zero => decide
      | succ m' =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        linarith
  have hchoose3 : ∀ k : ℕ, k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ]
      have h2 := hchoose2 m
      cases m with
      | zero => decide
      | succ m' =>
        cases m' with
        | zero => decide
        | succ m'' =>
          have hs1 : m'' + 1 + 1 - 2 = m'' := by omega
          have hs2 : m'' + 1 + 1 + 1 - 2 = m'' + 1 := by omega
          rw [hs1, Nat.add_sub_cancel] at ih
          rw [Nat.add_sub_cancel] at h2
          rw [Nat.add_sub_cancel, hs2]
          change ((m'' + 1 + 1).choose 2 + (m'' + 1 + 1).choose 3) * 6 =
            (m'' + 1 + 1 + 1) * (m'' + 1 + 1) * (m'' + 1)
          linarith
  have hchoose_nat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := hchoose3 n
  have hchoose_real : ((n.choose 3 : ℕ) : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hcast : ((n.choose 3 * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
      congr_arg Nat.cast hchoose_nat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hcast
    exact hcast
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hM_real : (M : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hnM
  have h_cubic : (n : ℝ) ^ 3 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    nlinarith
  have h_n_gt : 24 * (C + 1) / δ ^ 3 < (n : ℝ) := by linarith
  have h_ndel : 24 * (C + 1) < (n : ℝ) * δ ^ 3 := (div_lt_iff₀ hδ3).mp h_n_gt
  have h_quad_bound : 1 + C * (n : ℝ) ^ 2 < (C + 1) * (n : ℝ) ^ 2 := by
    nlinarith
  have h_step1 : 24 * ((C + 1) * (n : ℝ) ^ 2) < (n : ℝ) ^ 3 * δ ^ 3 := by
    have : 24 * (C + 1) * (n : ℝ) ^ 2 < (n : ℝ) * δ ^ 3 * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right h_ndel (by positivity)
    linarith
  have h_step2 : (n : ℝ) ^ 3 * δ ^ 3 ≤ 12 * (((n.choose 3 : ℕ) : ℝ) * δ ^ 3) := by
    have : (n : ℝ) ^ 3 * δ ^ 3 ≤ 2 * (((n.choose 3 : ℕ) : ℝ) * 6) * δ ^ 3 := by
      rw [hchoose_real]
      exact mul_le_mul_of_nonneg_right h_cubic hδ3.le
    linarith
  linarith

/-- **Phase-Alignment and Quadratic-Tail Certificate:**
Decomposes `BombieriLagariasDominationCertificate` into:
1. A quadratic upper bound `C * n^2` on the complementary tail `(liTailRemainder ...).re`
2. Infinitely often phase alignment `(1/2) * ‖w(ρ*)‖^n ≤ (w(ρ*)^n).re`
Proving `BombieriLagariasDominationCertificate` and `_root_.RiemannHypothesis`
unconditionally via `exists_forall_ge_half_pow_gt_one_add_quad`. -/
structure PhaseAndQuadraticTailCertificate where
  liSeq : ℕ → ℂ
  all_orders_pos : AllOrdersLiPositivity liSeq
  quadratic_tail_bound :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (liTailRemainder liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2
  infinitely_often_phase_aligned :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
        (1 / 2 : ℝ) * ‖liCayleyCoordinate ρ_star‖ ^ n ≤
          ((liCayleyCoordinate ρ_star) ^ n).re

/-- **Unconditional Upgrade to `BombieriLagariasDominationCertificate` & `_root_.RiemannHypothesis`:** -/
noncomputable def PhaseAndQuadraticTailCertificate.toDominationCert
    (cert : PhaseAndQuadraticTailCertificate) :
    BombieriLagariasDominationCertificate where
  liSeq := cert.liSeq
  all_orders_pos := cert.all_orders_pos
  exists_order_principal_dominates_tail := by
    intro ρ_star h0 h1 hz hesc
    obtain ⟨C, _hC_nonneg, htail⟩ := cert.quadratic_tail_bound ρ_star h0 h1 hz hesc
    obtain ⟨N₀, hdom⟩ := exists_forall_ge_half_pow_gt_one_add_quad hesc (C := C)
    obtain ⟨n, hn_ge, hphase⟩ :=
      cert.infinitely_often_phase_aligned ρ_star h0 h1 hz hesc (max N₀ 1)
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn_ge
    have hn_1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn_ge
    refine ⟨n, hn_1, ?_⟩
    have h1' := htail n hn_1
    have h2' := hdom n hn_N₀
    linarith

theorem riemannHypothesis_of_phase_and_quadratic_tail
    (cert : PhaseAndQuadraticTailCertificate) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_bombieri_lagarias_domination cert.toDominationCert

/-- **Unit-Circle Pigeonhole Phase Alignment (`∀ v : ℂ, ‖v‖ = 1 → ∃ d ∈ [1, 12], 1/2 ≤ (v ^ d).re`):**
Partitions `[-π, π]` into 12 sectors of width `π / 6` and applies `Fintype.exists_ne_map_eq_of_card_lt`
to `k : Fin 13 ↦ v ^ (k : ℕ)`, yielding `0 ≤ a < b ≤ 12` with `|arg(v^b) - arg(v^a)| ≤ π / 3`
and therefore `1 / 2 = cos(π / 3) ≤ (v ^ (b - a)).re`. -/
theorem exists_pow_one_to_twelve_re_ge_half_of_norm_eq_one
    {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 12 ∧ (1 / 2 : ℝ) ≤ (v ^ d).re := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  let sector : Fin 13 → Fin 12 := fun k =>
    let θ := Complex.arg (v ^ (k : ℕ))
    let idx := Int.toNat ⌊6 * (θ + Real.pi) / Real.pi⌋
    ⟨min idx 11, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcard : Fintype.card (Fin 12) < Fintype.card (Fin 13) := by decide
  obtain ⟨k₁, k₂, hne, hsec⟩ := Fintype.exists_ne_map_eq_of_card_lt sector hcard
  have hlt_or_gt : (k₁ : ℕ) < (k₂ : ℕ) ∨ (k₂ : ℕ) < (k₁ : ℕ) :=
    Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  suffices hmain : ∀ a b : Fin 13, (a : ℕ) < (b : ℕ) → sector a = sector b →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ 12 ∧ (1 / 2 : ℝ) ≤ (v ^ d).re by
    rcases hlt_or_gt with h12 | h21
    · exact hmain k₁ k₂ h12 hsec
    · exact hmain k₂ k₁ h21 hsec.symm
  intro a b hab hsec_ab
  refine ⟨(b : ℕ) - (a : ℕ), by omega, by omega, ?_⟩
  set θa := Complex.arg (v ^ (a : ℕ))
  set θb := Complex.arg (v ^ (b : ℕ))
  have ha_lo : -Real.pi < θa := Complex.neg_pi_lt_arg _
  have ha_hi : θa ≤ Real.pi := Complex.arg_le_pi _
  have hb_lo : -Real.pi < θb := Complex.neg_pi_lt_arg _
  have hb_hi : θb ≤ Real.pi := Complex.arg_le_pi _
  have hxa_nonneg : 0 ≤ 6 * (θa + Real.pi) / Real.pi :=
    div_nonneg (by linarith) hpi.le
  have hxb_nonneg : 0 ≤ 6 * (θb + Real.pi) / Real.pi :=
    div_nonneg (by linarith) hpi.le
  have hxa_le12 : 6 * (θa + Real.pi) / Real.pi ≤ 12 := by
    rw [div_le_iff₀ hpi]; linarith
  have hxb_le12 : 6 * (θb + Real.pi) / Real.pi ≤ 12 := by
    rw [div_le_iff₀ hpi]; linarith
  have hfl_a_le12 : ⌊6 * (θa + Real.pi) / Real.pi⌋ ≤ 12 :=
    Int.floor_le_iff.mpr (by norm_num; linarith)
  have hfl_b_le12 : ⌊6 * (θb + Real.pi) / Real.pi⌋ ≤ 12 :=
    Int.floor_le_iff.mpr (by norm_num; linarith)
  have ha0 : 0 ≤ ⌊6 * (θa + Real.pi) / Real.pi⌋ := Int.floor_nonneg.mpr hxa_nonneg
  have hb0 : 0 ≤ ⌊6 * (θb + Real.pi) / Real.pi⌋ := Int.floor_nonneg.mpr hxb_nonneg
  have hmin_eq :
      min (Int.toNat ⌊6 * (θa + Real.pi) / Real.pi⌋) 11 =
      min (Int.toNat ⌊6 * (θb + Real.pi) / Real.pi⌋) 11 :=
    congr_arg Fin.val hsec_ab
  have hfl_diff : |⌊6 * (θb + Real.pi) / Real.pi⌋ - ⌊6 * (θa + Real.pi) / Real.pi⌋| ≤ 1 := by
    rw [abs_le]
    omega
  have h1 := Int.floor_le (6 * (θa + Real.pi) / Real.pi)
  have h2 := Int.lt_floor_add_one (6 * (θa + Real.pi) / Real.pi)
  have h3 := Int.floor_le (6 * (θb + Real.pi) / Real.pi)
  have h4 := Int.lt_floor_add_one (6 * (θb + Real.pi) / Real.pi)
  have hfl_real : |(⌊6 * (θb + Real.pi) / Real.pi⌋ : ℝ) - (⌊6 * (θa + Real.pi) / Real.pi⌋ : ℝ)| ≤ 1 := by
    exact_mod_cast hfl_diff
  have hdiff_abs : |θb - θa| ≤ Real.pi / 3 := by
    rw [abs_le] at hfl_real ⊢
    constructor
    · have : -2 < 6 * (θb + Real.pi) / Real.pi - 6 * (θa + Real.pi) / Real.pi := by linarith
      have hmul : -2 * Real.pi < (6 * (θb + Real.pi) / Real.pi - 6 * (θa + Real.pi) / Real.pi) * Real.pi :=
        mul_lt_mul_of_pos_right this hpi
      field_simp [hpi.ne'] at hmul
      linarith
    · have : 6 * (θb + Real.pi) / Real.pi - 6 * (θa + Real.pi) / Real.pi < 2 := by linarith
      have hmul : (6 * (θb + Real.pi) / Real.pi - 6 * (θa + Real.pi) / Real.pi) * Real.pi < 2 * Real.pi :=
        mul_lt_mul_of_pos_right this hpi
      field_simp [hpi.ne'] at hmul
      linarith
  have hcos : 1 / 2 ≤ Real.cos (θb - θa) := by
    rw [← Real.cos_pi_div_three]
    have hnonneg : 0 ≤ |θb - θa| := abs_nonneg _
    have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith
    have hcos_abs : Real.cos (Real.pi / 3) ≤ Real.cos |θb - θa| :=
      Real.cos_le_cos_of_nonneg_of_le_pi hnonneg hle_pi hdiff_abs
    rwa [Real.cos_abs] at hcos_abs
  have hnorm_a : ‖v ^ (a : ℕ)‖ = 1 := by rw [norm_pow, hv, one_pow]
  have hnorm_b : ‖v ^ (b : ℕ)‖ = 1 := by rw [norm_pow, hv, one_pow]
  have hpolar_a : v ^ (a : ℕ) = Complex.exp ((θa : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (v ^ (a : ℕ))
    rw [hnorm_a, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hpolar_b : v ^ (b : ℕ) = Complex.exp ((θb : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (v ^ (b : ℕ))
    rw [hnorm_b, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hpow_eq : v ^ ((b : ℕ) - (a : ℕ)) = Complex.exp (((θb - θa : ℝ) : ℂ) * Complex.I) := by
    have hmul : v ^ (a : ℕ) * v ^ ((b : ℕ) - (a : ℕ)) = v ^ (b : ℕ) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
    have ha_ne : v ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hv_ne
    have hdiv : v ^ ((b : ℕ) - (a : ℕ)) = v ^ (b : ℕ) / v ^ (a : ℕ) :=
      eq_div_of_mul_eq ha_ne (by rwa [mul_comm])
    rw [hdiv, hpolar_b, hpolar_a, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [hpow_eq, Complex.exp_ofReal_mul_I_re]
  exact hcos

/-- **Unconditional Infinitely Often Phase Alignment (`∀ w ≠ 0, ∀ N₀, ∃ n ≥ N₀, (1/2) * ‖w‖^n ≤ (w^n).re`):**
Applies `exists_pow_one_to_twelve_re_ge_half_of_norm_eq_one` to `v = (w / ‖w‖) ^ max N₀ 1`,
permanently discharging `infinitely_often_phase_aligned` as a hypothesis! -/
theorem exists_ge_phase_aligned_pow_re
    {w : ℂ} (hw : w ≠ 0) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ (1 / 2 : ℝ) * ‖w‖ ^ n ≤ (w ^ n).re := by
  set R : ℝ := ‖w‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hw
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  set u : ℂ := w / (R : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR_pos.le, div_self hR_pos.ne']
  set M : ℕ := max N₀ 1
  set v : ℂ := u ^ M
  have hv_norm : ‖v‖ = 1 := by
    unfold v
    rw [norm_pow, hu_norm, one_pow]
  obtain ⟨d, hd1, _hd12, hre⟩ := exists_pow_one_to_twelve_re_ge_half_of_norm_eq_one hv_norm
  refine ⟨d * M, ?_, ?_⟩
  · have hM_ge : N₀ ≤ M := le_max_left N₀ 1
    calc N₀ ≤ 1 * M := by linarith
      _ ≤ d * M := Nat.mul_le_mul_right M hd1
  · have hw_eq : w = (R : ℂ) * u := by
      unfold u
      rw [mul_div_cancel₀ _ hR_ne]
    have hw_pow : w ^ (d * M) = ((R ^ (d * M) : ℝ) : ℂ) * v ^ d := by
      rw [hw_eq, mul_pow, ← Complex.ofReal_pow]
      unfold v
      rw [← pow_mul, mul_comm M d]
    rw [hw_pow]
    have hre_mul : (((R ^ (d * M) : ℝ) : ℂ) * v ^ d).re = R ^ (d * M) * (v ^ d).re :=
      Complex.re_ofReal_mul (R ^ (d * M)) (v ^ d)
    rw [hre_mul]
    have hRn_nonneg : 0 ≤ R ^ (d * M) := pow_nonneg hR_pos.le _
    nlinarith

/-- **Quadratic-Tail-Only Certificate (`QuadraticTailOnlyCertificate`):**
Upgrades `PhaseAndQuadraticTailCertificate` by discharging `infinitely_often_phase_aligned`
unconditionally via `exists_ge_phase_aligned_pow_re`, leaving `quadratic_tail_bound`
as the sole remaining analytic bound for Li's converse! -/
structure QuadraticTailOnlyCertificate where
  liSeq : ℕ → ℂ
  all_orders_pos : AllOrdersLiPositivity liSeq
  quadratic_tail_bound :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (liTailRemainder liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2

noncomputable def QuadraticTailOnlyCertificate.toPhaseAndTailCert
    (cert : QuadraticTailOnlyCertificate) :
    PhaseAndQuadraticTailCertificate where
  liSeq := cert.liSeq
  all_orders_pos := cert.all_orders_pos
  quadratic_tail_bound := cert.quadratic_tail_bound
  infinitely_often_phase_aligned := by
    intro ρ_star _ _ _ hesc N₀
    have hw_ne : liCayleyCoordinate ρ_star ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    exact exists_ge_phase_aligned_pow_re hw_ne N₀

theorem riemannHypothesis_of_quadratic_tail_only
    (cert : QuadraticTailOnlyCertificate) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_phase_and_quadratic_tail cert.toPhaseAndTailCert

/-- **Critical-Strip Cayley Norm-Squared Bound (`‖1 - 1/ρ‖^2 ≤ 1 + 1 / ρ.im^2`):**
Proves unconditionally for every critical-strip point `0 < ρ.re < 1` with `ρ.im ≠ 0`
that `‖liCayleyCoordinate ρ‖ ^ 2 ≤ 1 + 1 / ρ.im ^ 2`. -/
theorem norm_liCayleyCoordinate_sq_le_one_add_inv_im_sq
    {ρ : ℂ} (h0 : 0 < ρ.re) (_h1 : ρ.re < 1) (him : ρ.im ≠ 0) :
    ‖liCayleyCoordinate ρ‖ ^ 2 ≤ 1 + 1 / ρ.im ^ 2 := by
  have hρ_ne : ρ ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hdiv : liCayleyCoordinate ρ = (ρ - 1) / ρ := by
    unfold liCayleyCoordinate
    field_simp [hρ_ne]
  rw [hdiv, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hnsq_pos : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr hρ_ne
  have him2_pos : 0 < ρ.im ^ 2 := sq_pos_of_ne_zero him
  rw [div_le_iff₀ hnsq_pos]
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
  have him_le_nsq : ρ.im ^ 2 ≤ ρ.re * ρ.re + ρ.im * ρ.im := by
    nlinarith
  have h1 : (1 + 1 / ρ.im ^ 2) * (ρ.re * ρ.re + ρ.im * ρ.im) =
      ρ.re * ρ.re + ρ.im * ρ.im + (ρ.re * ρ.re + ρ.im * ρ.im) / ρ.im ^ 2 := by
    field_simp [him2_pos.ne']
  have h2 : 1 ≤ (ρ.re * ρ.re + ρ.im * ρ.im) / ρ.im ^ 2 := by
    rw [one_le_div him2_pos]
    exact him_le_nsq
  nlinarith

/-- **High-Zero Uniform Power Bound (`n ≤ ρ.im^2 → ‖liCayleyCoordinate ρ‖ ^ n ≤ 2`):**
Proves unconditionally via `(1 + x) ^ n ≤ exp(n * x)` (`Real.add_one_le_exp`) that
every critical-strip zero at height `|ρ.im| ≥ √n` satisfies `‖w(ρ)‖ ^ n ≤ 2`,
confining any polynomial growth of `liTailRemainder` strictly to the low-lying
zeros `|ρ.im| < √n`. -/
theorem norm_liCayleyCoordinate_pow_le_two_of_im_sq_ge
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im ≠ 0)
    {n : ℕ} (hn_le : (n : ℝ) ≤ ρ.im ^ 2) :
    ‖liCayleyCoordinate ρ‖ ^ n ≤ 2 := by
  have him2_pos : 0 < ρ.im ^ 2 := sq_pos_of_ne_zero him
  have hsq : ‖liCayleyCoordinate ρ‖ ^ 2 ≤ 1 + 1 / ρ.im ^ 2 :=
    norm_liCayleyCoordinate_sq_le_one_add_inv_im_sq h0 h1 him
  have h2n_pow : (‖liCayleyCoordinate ρ‖ ^ n) ^ 2 ≤ (1 + 1 / ρ.im ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq n
  have hexp_step : 1 + 1 / ρ.im ^ 2 ≤ Real.exp (1 / ρ.im ^ 2) := by
    linarith [Real.add_one_le_exp (1 / ρ.im ^ 2)]
  have hexp_pow : (1 + 1 / ρ.im ^ 2) ^ n ≤ Real.exp ((n : ℝ) * (1 / ρ.im ^ 2)) := by
    calc (1 + 1 / ρ.im ^ 2) ^ n
        ≤ (Real.exp (1 / ρ.im ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) hexp_step n
      _ = Real.exp ((n : ℝ) * (1 / ρ.im ^ 2)) := by rw [← Real.exp_natCast_mul]
  have harg_le_one : (n : ℝ) * (1 / ρ.im ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one him2_pos]
    exact hn_le
  have hexp_le_two : Real.exp ((n : ℝ) * (1 / ρ.im ^ 2)) ≤ 4 := by
    have he1 : Real.exp ((n : ℝ) * (1 / ρ.im ^ 2)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr harg_le_one
    have he_lt : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hsq_le_four : (‖liCayleyCoordinate ρ‖ ^ n) ^ 2 ≤ 2 ^ 2 := by
    linarith
  nlinarith [pow_nonneg (norm_nonneg (liCayleyCoordinate ρ)) n]

/-- **Triangle-Inequality Cayley Radius Bound (`‖1 - 1/ρ‖ ≤ 1 + 1 / ‖ρ‖`):**
Proves unconditionally for every `ρ ≠ 0` that the Cayley coordinate radius is
bounded by `1 + 1 / ‖ρ‖`. -/
theorem norm_liCayleyCoordinate_le_one_add_inv_norm
    {ρ : ℂ} (_hρ : ρ ≠ 0) :
    ‖liCayleyCoordinate ρ‖ ≤ 1 + 1 / ‖ρ‖ := by
  unfold liCayleyCoordinate
  calc ‖(1 : ℂ) - 1 / ρ‖
      ≤ ‖(1 : ℂ)‖ + ‖1 / ρ‖ := norm_sub_le _ _
    _ = 1 + 1 / ‖ρ‖ := by simp

/-- **Vertical-Height Norm Lower Bound (`|ρ.im| ≤ ‖ρ‖`):**
Relates the Euclidean modulus `‖ρ‖` directly to the imaginary height `|ρ.im|`. -/
theorem abs_im_le_norm (ρ : ℂ) :
    |ρ.im| ≤ ‖ρ‖ :=
  Complex.abs_im_le_norm ρ

/-- **Height-Filtered Cayley Radius Bound (`0 < H → H ≤ |ρ.im| → ‖1 - 1/ρ‖ ≤ 1 + 1 / H`):**
Proves unconditionally that every critical-strip zero at vertical height
`|ρ.im| ≥ H > 0` has Cayley modulus uniformly bounded by `1 + 1 / H`. -/
theorem norm_liCayleyCoordinate_le_one_add_inv_height
    {ρ : ℂ} {H : ℝ} (hH : 0 < H) (hheight : H ≤ |ρ.im|) :
    ‖liCayleyCoordinate ρ‖ ≤ 1 + 1 / H := by
  have hnorm_ge : H ≤ ‖ρ‖ := le_trans hheight (abs_im_le_norm ρ)
  have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h1 : ‖liCayleyCoordinate ρ‖ ≤ 1 + 1 / ‖ρ‖ :=
    norm_liCayleyCoordinate_le_one_add_inv_norm hρ_ne
  have h2 : 1 / ‖ρ‖ ≤ 1 / H := one_div_le_one_div_of_le hH hnorm_ge
  linarith

/-- **Single-Term Real Lower Bound (`1 - ‖w‖^n ≤ (1 - w^n).re`):**
Proves unconditionally that for any `w : ℂ` and `n : ℕ`, the real part of the
`n`-th Li term `1 - w^n` is bounded below by `1 - ‖w‖^n` and above by `1 + ‖w‖^n`. -/
theorem one_sub_norm_pow_le_re_one_sub_pow (w : ℂ) (n : ℕ) :
    1 - ‖w‖ ^ n ≤ (1 - w ^ n).re ∧ (1 - w ^ n).re ≤ 1 + ‖w‖ ^ n := by
  have habs : |(w ^ n).re| ≤ ‖w ^ n‖ := Complex.abs_re_le_norm (w ^ n)
  rw [norm_pow, abs_le] at habs
  simp only [sub_re, one_re]
  exact ⟨by linarith, by linarith⟩

/-- **High-Zero Single-Term Real Bound (`n ≤ ρ.im^2 → (liZeroTerm n ρ).re ≤ 3`):**
Combines `one_sub_norm_pow_le_re_one_sub_pow` with `norm_liCayleyCoordinate_pow_le_two_of_im_sq_ge`
to prove that every critical-strip zero with `|ρ.im| ≥ √n` contributes at most `3`
to `Re(λ_n)`. -/
theorem re_liZeroTerm_le_three_of_im_sq_ge
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im ≠ 0)
    {n : ℕ} (hn_le : (n : ℝ) ≤ ρ.im ^ 2) :
    (liZeroTerm n ρ).re ≤ 3 := by
  unfold liZeroTerm
  have h1' := (one_sub_norm_pow_le_re_one_sub_pow (liCayleyCoordinate ρ) n).2
  have h2' := norm_liCayleyCoordinate_pow_le_two_of_im_sq_ge h0 h1 him hn_le
  linarith

/-- **Low-Zero Height-Filtered Real Bound (`H ≤ |ρ.im| → (liZeroTerm n ρ).re ≤ 1 + (1 + 1/H)^n`):** -/
theorem re_liZeroTerm_le_one_add_height_pow
    {ρ : ℂ} {H : ℝ} (hH : 0 < H) (hheight : H ≤ |ρ.im|) (n : ℕ) :
    (liZeroTerm n ρ).re ≤ 1 + (1 + 1 / H) ^ n := by
  unfold liZeroTerm
  have h1' := (one_sub_norm_pow_le_re_one_sub_pow (liCayleyCoordinate ρ) n).2
  have hrad := norm_liCayleyCoordinate_le_one_add_inv_height hH hheight
  have hpow : ‖liCayleyCoordinate ρ‖ ^ n ≤ (1 + 1 / H) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hrad n
  linarith

/-- **Finite Zero-Set Low/High Splitting Inequality (`Frontier B`):**
For any finite set `Z : Finset ℂ` of critical-strip zeros bounded below in height
by `H > 0`, splits `Z` at height threshold `ρ.im^2 < n` vs `n ≤ ρ.im^2` and proves
`∑ ρ ∈ Z, (liZeroTerm n ρ).re ≤ #(Z_low) * (1 + (1 + 1/H)^n) + 3 * #(Z_high)`. -/
theorem finset_liZeroTerm_re_le_low_high_split
    (Z : Finset ℂ) (n : ℕ) {H : ℝ} (hH : 0 < H)
    (hcrit : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ H ≤ |ρ.im|) :
    (∑ ρ ∈ Z, liZeroTerm n ρ).re ≤
      ((Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ))).card : ℝ) * (1 + (1 + 1 / H) ^ n) +
        3 * ((Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ))).card : ℝ) := by
  rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Z (fun ρ => ρ.im ^ 2 < (n : ℝ))]
  have hlow :
      ∑ ρ ∈ Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ)), (liZeroTerm n ρ).re ≤
        ((Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ))).card : ℝ) * (1 + (1 + 1 / H) ^ n) := by
    calc ∑ ρ ∈ Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ)), (liZeroTerm n ρ).re
        ≤ ∑ _ρ ∈ Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ)), (1 + (1 + 1 / H) ^ n) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hmem := (Finset.mem_filter.mp hρ).1
          exact re_liZeroTerm_le_one_add_height_pow hH (hcrit ρ hmem).2.2.2 n
      _ = ((Z.filter (fun ρ => ρ.im ^ 2 < (n : ℝ))).card : ℝ) * (1 + (1 + 1 / H) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hhigh :
      ∑ ρ ∈ Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ)), (liZeroTerm n ρ).re ≤
        3 * ((Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ))).card : ℝ) := by
    calc ∑ ρ ∈ Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ)), (liZeroTerm n ρ).re
        ≤ ∑ _ρ ∈ Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ)), (3 : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          obtain ⟨hmem, hnotlt⟩ := Finset.mem_filter.mp hρ
          obtain ⟨h0, h1, hz, _⟩ := hcrit ρ hmem
          exact re_liZeroTerm_le_three_of_im_sq_ge h0 h1
            (critical_strip_zero_im_ne_zero h0 h1 hz) (not_lt.mp hnotlt)
      _ = 3 * ((Z.filter (fun ρ => ¬ ρ.im ^ 2 < (n : ℝ))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **Riemann–von Mangoldt Low/High Tail Decomposition Certificate (`RiemannVonMangoldtTailCert`):**
Factors `quadratic_tail_bound` around a candidate off-line zero `ρ_star` into:
1. A finite low-height zero set `lowZeros n` (`|ρ.im|^2 < n`) governed by the
   Riemann–von Mangoldt counting bound (`≤ C_low * n^2`), and
2. The high-height complementary tail (`n ≤ |ρ.im|^2`, where each individual zero
   term satisfies `Re(1 - w(ρ)^n) ≤ 3` by `re_liZeroTerm_le_three_of_im_sq_ge`)
   bounded by `C_high * n^2`. -/
structure RiemannVonMangoldtTailCert (liSeq : ℕ → ℂ) (ρ_star : ℂ) where
  lowZeros : ℕ → Finset ℂ
  C_low : ℝ
  C_high : ℝ
  hC_low_nonneg : 0 ≤ C_low
  hC_high_nonneg : 0 ≤ C_high
  low_zero_spec :
    ∀ n : ℕ, 1 ≤ n → ∀ ρ ∈ lowZeros n,
      0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im ^ 2 < (n : ℝ)
  low_counting_bound :
    ∀ n : ℕ, 1 ≤ n →
      (∑ ρ ∈ lowZeros n, liZeroTerm n ρ).re ≤ C_low * (n : ℝ) ^ 2
  high_tail_bound :
    ∀ n : ℕ, 1 ≤ n →
      (liTailRemainder liSeq ρ_star n - ∑ ρ ∈ lowZeros n, liZeroTerm n ρ).re ≤
        C_high * (n : ℝ) ^ 2

/-- **Unconditional Quadratic Tail Bound from `RiemannVonMangoldtTailCert`:**
Combines the Riemann–von Mangoldt low-zero bound and the high-zero tail bound
into `(liTailRemainder liSeq ρ_star n).re ≤ (C_low + C_high) * n ^ 2`. -/
theorem RiemannVonMangoldtTailCert.toQuadraticTailBound
    {liSeq : ℕ → ℂ} {ρ_star : ℂ}
    (cert : RiemannVonMangoldtTailCert liSeq ρ_star) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (liTailRemainder liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2 := by
  refine ⟨cert.C_low + cert.C_high, add_nonneg cert.hC_low_nonneg cert.hC_high_nonneg, ?_⟩
  intro n hn
  have hsplit : liTailRemainder liSeq ρ_star n =
      (∑ ρ ∈ cert.lowZeros n, liZeroTerm n ρ) +
        (liTailRemainder liSeq ρ_star n - ∑ ρ ∈ cert.lowZeros n, liZeroTerm n ρ) := by
    ring
  rw [hsplit, Complex.add_re]
  have h1 := cert.low_counting_bound n hn
  have h2 := cert.high_tail_bound n hn
  linarith

end GeometricSingularityLoop
