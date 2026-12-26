module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GeometricSingularityLoop.PaleyWienerBumpRealization

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Compact Support Cutoff for Prime-Power Orbit Terms:**
If `Real.exp pw.A < (p : ℝ) ^ m` (equivalently `pw.A < m * log p`), then
`weilPrimePowerTerm pw.f p m = 0`. -/
theorem weilPrimePowerTerm_eq_zero_of_exp_lt_pow
    (pw : PaleyWienerTestFunction) {p m : ℕ} (hp : p.Prime)
    (hgt : Real.exp pw.A < (p : ℝ) ^ m) :
    weilPrimePowerTerm pw.f p m = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog : pw.A < orbitPeriod p m := by
    unfold orbitPeriod
    have h1 := Real.log_lt_log (Real.exp_pos pw.A) hgt
    rw [Real.log_exp, Real.log_pow] at h1
    exact h1
  have hpos_period : 0 < orbitPeriod p m := lt_trans pw.hA hlog
  have h1 : pw.f (orbitPeriod p m) = 0 :=
    pw.support_subset _ (by rwa [abs_of_pos hpos_period])
  have h2 : pw.f (-orbitPeriod p m) = 0 :=
    pw.support_subset _ (by rwa [abs_neg, abs_of_pos hpos_period])
  unfold weilPrimePowerTerm
  rw [h1, h2, add_zero, mul_zero]

/-- Elementary cutoff: for any prime `p` and `m : ℕ`, if `Nat.floor (Real.exp pw.A) < m + 1`,
then `Real.exp pw.A < (p : ℝ) ^ (m + 1)`. -/
theorem exp_lt_prime_pow_of_floor_lt
    (pw : PaleyWienerTestFunction) {p m : ℕ} (hp : p.Prime)
    (hm : Nat.floor (Real.exp pw.A) < m + 1) :
    Real.exp pw.A < (p : ℝ) ^ (m + 1) := by
  have hlt1 : Real.exp pw.A < ((m + 1 : ℕ) : ℝ) := (Nat.floor_lt (Real.exp_pos pw.A).le).mp hm
  have h2_le_p : (2 : ℕ) ≤ p := hp.two_le
  have hnat_lt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  have hpow_le : 2 ^ (m + 1) ≤ p ^ (m + 1) := Nat.pow_le_pow_left h2_le_p (m + 1)
  have hnat : ((m + 1 : ℕ) : ℝ) < (p : ℝ) ^ (m + 1) := by
    exact_mod_cast lt_of_lt_of_le hnat_lt hpow_le
  exact lt_trans hlt1 hnat

/-- Cutoff in the prime variable: if `Nat.floor (Real.exp pw.A) < p`, then every
power `p ^ (m + 1)` exceeds `Real.exp pw.A`. -/
theorem exp_lt_prime_pow_of_floor_lt_prime
    (pw : PaleyWienerTestFunction) {p m : ℕ} (hp : p.Prime)
    (hfp : Nat.floor (Real.exp pw.A) < p) :
    Real.exp pw.A < (p : ℝ) ^ (m + 1) := by
  have hlt1 : Real.exp pw.A < (p : ℝ) := (Nat.floor_lt (Real.exp_pos pw.A).le).mp hfp
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp_ge1 (Nat.succ_pos m)
  exact lt_of_lt_of_le hlt1 hpow_ge

/-- **Exact Finite Inner Sum for Every Prime `p`:** -/
theorem primeOrbitInner_tsum_eq_finsetSum
    (pw : PaleyWienerTestFunction) {p : ℕ} (hp : p.Prime) :
    (∑' m : ℕ, weilPrimePowerTerm pw.f p (m + 1)) =
      ∑ m ∈ Finset.range (Nat.floor (Real.exp pw.A)),
        weilPrimePowerTerm pw.f p (m + 1) := by
  apply tsum_eq_sum
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw hp
    (exp_lt_prime_pow_of_floor_lt pw hp (Nat.lt_succ_of_le hm))

/-- **Unconditional Inner Series Summability:** -/
theorem primeOrbitInner_summable
    (pw : PaleyWienerTestFunction) {p : ℕ} (hp : p.Prime) :
    Summable (fun m : ℕ => weilPrimePowerTerm pw.f p (m + 1)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (Real.exp pw.A))) ?_
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw hp
    (exp_lt_prime_pow_of_floor_lt pw hp (Nat.lt_succ_of_le hm))

/-- Vanishing of the entire inner prime-orbit sum whenever `⌊exp A⌋₊ < p`. -/
theorem primeOrbitInner_eq_zero_of_floor_lt_prime
    (pw : PaleyWienerTestFunction) {p : ℕ} (hp : p.Prime)
    (hfp : Nat.floor (Real.exp pw.A) < p) :
    (∑' m : ℕ, weilPrimePowerTerm pw.f p (m + 1)) = 0 := by
  have hzero : (fun m : ℕ => weilPrimePowerTerm pw.f p (m + 1)) = 0 := by
    ext m
    exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw hp
      (exp_lt_prime_pow_of_floor_lt_prime pw hp hfp)
  rw [hzero]
  exact tsum_zero

/-- **Exact Finite Prime-Power Formula for `explicitPrimeOrbitTrace pw.f`:**
For every `pw : PaleyWienerTestFunction`, the infinite double series collapses
unconditionally to an explicit finite sum over primes `p ≤ ⌊exp pw.A⌋₊` and
exponents `1 ≤ k ≤ ⌊exp pw.A⌋₊`. -/
theorem explicitPrimeOrbitTrace_eq_finite_sum (pw : PaleyWienerTestFunction) :
    explicitPrimeOrbitTrace pw.f =
      ∑ p ∈ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime,
        ∑ m ∈ Finset.range (Nat.floor (Real.exp pw.A)),
          weilPrimePowerTerm pw.f p (m + 1) := by
  unfold explicitPrimeOrbitTrace
  let S : Finset {p : ℕ // p.Prime} :=
    ((Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime).subtype Nat.Prime
  have htsum :
      (∑' p : {p : ℕ // p.Prime}, ∑' m : ℕ, weilPrimePowerTerm pw.f p.1 (m + 1)) =
      ∑ p ∈ S, ∑' m : ℕ, weilPrimePowerTerm pw.f p.1 (m + 1) := by
    apply tsum_eq_sum
    intro p hp
    have hnotmem : p.1 ∉ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime := by
      intro hm
      exact hp (Finset.mem_subtype.mpr hm)
    have hgt : Nat.floor (Real.exp pw.A) < p.1 := by
      by_contra hle
      push Not at hle
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), p.2⟩)
    exact primeOrbitInner_eq_zero_of_floor_lt_prime pw p.2 hgt
  rw [htsum]
  have hsub_eq :
      ∑ p ∈ S, ∑' m : ℕ, weilPrimePowerTerm pw.f p.1 (m + 1) =
      ∑ p ∈ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime,
        ∑' m : ℕ, weilPrimePowerTerm pw.f p (m + 1) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩
    · intro _ _; rfl
  rw [hsub_eq]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact primeOrbitInner_tsum_eq_finsetSum pw (Finset.mem_filter.mp hp).2

/-- **Unconditional Outer Series Summability of `explicitPrimeOrbitTrace pw.f`:** -/
theorem explicitPrimeOrbitTrace_summable_outer (pw : PaleyWienerTestFunction) :
    Summable (fun p : {p : ℕ // p.Prime} =>
      ∑' m : ℕ, weilPrimePowerTerm pw.f p.1 (m + 1)) := by
  let S : Finset {p : ℕ // p.Prime} :=
    ((Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime).subtype Nat.Prime
  refine summable_of_ne_finset_zero (s := S) ?_
  intro p hp
  have hnotmem : p.1 ∉ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime :=
    fun hm => hp (Finset.mem_subtype.mpr hm)
  have hgt : Nat.floor (Real.exp pw.A) < p.1 := by
    by_contra hle
    push Not at hle
    exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), p.2⟩)
  exact primeOrbitInner_eq_zero_of_floor_lt_prime pw p.2 hgt

/-- **Hermitian Symmetry of Individual Prime-Power Terms:** -/
theorem weilPrimePowerTerm_involution (f : ℝ → ℂ) (p m : ℕ) :
    weilPrimePowerTerm (weilInvolution f) p m =
      starRingEnd ℂ (weilPrimePowerTerm f p m) := by
  unfold weilPrimePowerTerm weilInvolution
  simp only [map_mul, map_add, Complex.conj_ofReal, neg_neg, add_comm]

/-- **Hermitian Symmetry of `explicitPrimeOrbitTrace` on `PaleyWienerTestFunction`:** -/
theorem explicitPrimeOrbitTrace_involution (pw : PaleyWienerTestFunction) :
    explicitPrimeOrbitTrace (weilInvolution pw.f) =
      starRingEnd ℂ (explicitPrimeOrbitTrace pw.f) := by
  have hA : pw.involution.A = pw.A := rfl
  change explicitPrimeOrbitTrace pw.involution.f =
    starRingEnd ℂ (explicitPrimeOrbitTrace pw.f)
  rw [explicitPrimeOrbitTrace_eq_finite_sum pw.involution,
      explicitPrimeOrbitTrace_eq_finite_sum pw, hA, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact weilPrimePowerTerm_involution pw.f p (m + 1)

/-- **Unconditional Real-Valuedness of the Prime-Orbit Trace on Self-Convolutions:**
For every `pw : PaleyWienerTestFunction`, `(explicitPrimeOrbitTrace (f * f̃)).im = 0`. -/
theorem explicitPrimeOrbitTrace_selfConvolution_im_eq_zero (pw : PaleyWienerTestFunction) :
    (explicitPrimeOrbitTrace (weilSelfConvolution pw.f)).im = 0 := by
  have h := explicitPrimeOrbitTrace_involution pw.selfConvolveUnconditional
  change explicitPrimeOrbitTrace (weilInvolution (weilSelfConvolution pw.f)) =
    starRingEnd ℂ (explicitPrimeOrbitTrace (weilSelfConvolution pw.f)) at h
  rw [weilInvolution_weilSelfConvolution] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **Linearity of `explicitPrimeOrbitTrace` Under Scalar Multiplication:** -/
theorem explicitPrimeOrbitTrace_smul (c : ℂ) (pw : PaleyWienerTestFunction) :
    explicitPrimeOrbitTrace (pw.smul c).f = c * explicitPrimeOrbitTrace pw.f := by
  rw [explicitPrimeOrbitTrace_eq_finite_sum (pw.smul c),
      explicitPrimeOrbitTrace_eq_finite_sum pw]
  change ∑ p ∈ _, ∑ m ∈ _, weilPrimePowerTerm (fun u => c * pw.f u) p (m + 1) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold weilPrimePowerTerm
  ring

/-- **Linearity of `explicitPrimeOrbitTrace` Under Addition:** -/
theorem explicitPrimeOrbitTrace_add (pw₁ pw₂ : PaleyWienerTestFunction) :
    explicitPrimeOrbitTrace (pw₁.add pw₂).f =
      explicitPrimeOrbitTrace pw₁.f + explicitPrimeOrbitTrace pw₂.f := by
  have hsub :
      ∀ (pw : PaleyWienerTestFunction) (B : ℝ), pw.A ≤ B →
        explicitPrimeOrbitTrace pw.f =
          ∑ p ∈ (Finset.range (Nat.floor (Real.exp B) + 1)).filter Nat.Prime,
            ∑ m ∈ Finset.range (Nat.floor (Real.exp B)),
              weilPrimePowerTerm pw.f p (m + 1) := by
    intro pw B hAB
    rw [explicitPrimeOrbitTrace_eq_finite_sum pw]
    have hfl : Nat.floor (Real.exp pw.A) ≤ Nat.floor (Real.exp B) :=
      Nat.floor_mono (Real.exp_le_exp.mpr hAB)
    have houter :
        ((Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime) ⊆
        ((Finset.range (Nat.floor (Real.exp B) + 1)).filter Nat.Prime) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hinner :
        Finset.range (Nat.floor (Real.exp pw.A)) ⊆ Finset.range (Nat.floor (Real.exp B)) :=
      Finset.range_mono hfl
    calc ∑ p ∈ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime,
            ∑ m ∈ Finset.range (Nat.floor (Real.exp pw.A)),
              weilPrimePowerTerm pw.f p (m + 1)
        = ∑ p ∈ (Finset.range (Nat.floor (Real.exp pw.A) + 1)).filter Nat.Prime,
            ∑ m ∈ Finset.range (Nat.floor (Real.exp B)),
              weilPrimePowerTerm pw.f p (m + 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          apply Finset.sum_subset hinner
          intro m _ hnot
          rw [Finset.mem_range, not_lt] at hnot
          exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw (Finset.mem_filter.mp hp).2
            (exp_lt_prime_pow_of_floor_lt pw (Finset.mem_filter.mp hp).2 (Nat.lt_succ_of_le hnot))
      _ = ∑ p ∈ (Finset.range (Nat.floor (Real.exp B) + 1)).filter Nat.Prime,
            ∑ m ∈ Finset.range (Nat.floor (Real.exp B)),
              weilPrimePowerTerm pw.f p (m + 1) := by
          apply Finset.sum_subset houter
          intro p hpB hnot
          rw [Finset.mem_filter, Finset.mem_range] at hpB hnot
          push Not at hnot
          have hgt : Nat.floor (Real.exp pw.A) < p := by
            by_contra hle
            push Not at hle
            exact hnot (Nat.lt_succ_of_le hle) hpB.2
          refine Finset.sum_eq_zero fun m _ => ?_
          exact weilPrimePowerTerm_eq_zero_of_exp_lt_pow pw hpB.2
            (exp_lt_prime_pow_of_floor_lt_prime pw hpB.2 hgt)
  rw [hsub (pw₁.add pw₂) (max pw₁.A pw₂.A) le_rfl,
      hsub pw₁ (max pw₁.A pw₂.A) (le_max_left _ _),
      hsub pw₂ (max pw₁.A pw₂.A) (le_max_right _ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold weilPrimePowerTerm PaleyWienerTestFunction.add
  dsimp only
  ring

end GeometricSingularityLoop
