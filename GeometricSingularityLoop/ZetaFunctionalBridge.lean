module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Riemann Completed Xi-Function (`ξ(s) = ½ s (s - 1) Λ(s)`):** -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s

/-- **Functional Reflection Symmetry (`ξ(1 - s) = ξ(s)`):** -/
theorem riemannXi_one_sub (s : ℂ) :
    riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta_one_sub]
  ring

/-- Inside the critical strip `0 < Re(s) < 1`, `s ≠ 0` and `s ≠ 1`. -/
theorem critical_strip_ne_zero_and_ne_one {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    s ≠ 0 ∧ s ≠ 1 := by
  refine ⟨?_, ?_⟩
  · intro hs0; rw [hs0] at h0; simp at h0
  · intro hs1; rw [hs1] at h1; norm_num at h1

theorem riemannXi_prefactor_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    (1 / 2 : ℂ) * s * (s - 1) ≠ 0 := by
  obtain ⟨hs0, hs1⟩ := critical_strip_ne_zero_and_ne_one h0 h1
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)

theorem critical_strip_gammaR_ne_zero {s : ℂ} (h0 : 0 < s.re) :
    s.Gammaℝ ≠ 0 := by
  intro hgam
  obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp hgam
  have hre : s.re = (-(2 * (m : ℂ))).re := congr_arg Complex.re hm
  simp at hre
  linarith

theorem riemannZeta_eq_zero_iff_riemannXi_eq_zero
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ riemannXi s = 0 := by
  obtain ⟨hs0, _⟩ := critical_strip_ne_zero_and_ne_one h0 h1
  have hpref := riemannXi_prefactor_ne_zero h0 h1
  have hgam := critical_strip_gammaR_ne_zero h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  unfold riemannXi
  rw [mul_eq_zero]
  constructor
  · rintro (hcomp | hgam0)
    · exact Or.inr hcomp
    · exact absurd hgam0 hgam
  · rintro (hpref0 | hcomp)
    · exact absurd hpref0 hpref
    · exact Or.inl hcomp

/-- **Symmetric Zero Pairing Across `Re(s) = 1/2`:** -/
theorem riemannZeta_critical_strip_zero_symm
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  have h0' : 0 < (1 - s).re := by simp; linarith
  have h1' : (1 - s).re < 1 := by simp; linarith
  rw [riemannZeta_eq_zero_iff_riemannXi_eq_zero h0' h1', riemannXi_one_sub]
  exact (riemannZeta_eq_zero_iff_riemannXi_eq_zero h0 h1).mp hz

/-- **Paired Dirichlet Alternating Eta Term (`(2k + 1)^(-s) - (2k + 2)^(-s)`):** -/
noncomputable def dirichletEtaPairTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

/-- **Regularized Dirichlet Eta Function (`∑' k, ((2k + 1)^(-s) - (2k + 2)^(-s))`):** -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  ∑' k : ℕ, dirichletEtaPairTerm k s

/-- **Strict Positivity of Each Paired Eta Term for Real `σ > 0`:**
Proves unconditionally that for every `σ > 0` and `k : ℕ`, `dirichletEtaPairTerm k (σ : ℂ)`
is purely real with strictly positive real part. -/
theorem dirichletEtaPairTerm_ofReal_pos
    {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    (dirichletEtaPairTerm k (σ : ℂ)).im = 0 ∧
      0 < (dirichletEtaPairTerm k (σ : ℂ)).re := by
  unfold dirichletEtaPairTerm
  have h1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  have h12 : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * k + 1 < 2 * k + 2 by omega)
  have hr1 : (((2 * k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) =
      ((((2 * k + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow h1_pos.le]
  have hr2 : (((2 * k + 2 : ℕ) : ℂ) ^ (-(σ : ℂ))) =
      ((((2 * k + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow h2_pos.le]
  rw [hr1, hr2]
  simp only [sub_im, Complex.ofReal_im, sub_self, sub_re, Complex.ofReal_re, true_and]
  have hp1 : 0 < ((2 * k + 1 : ℕ) : ℝ) ^ σ := Real.rpow_pos_of_pos h1_pos σ
  have hp12 : ((2 * k + 1 : ℕ) : ℝ) ^ σ < ((2 * k + 2 : ℕ) : ℝ) ^ σ :=
    Real.rpow_lt_rpow h1_pos.le h12 hσ
  rw [Real.rpow_neg h1_pos.le, Real.rpow_neg h2_pos.le]
  have hinv : (((2 * k + 2 : ℕ) : ℝ) ^ σ)⁻¹ < (((2 * k + 1 : ℕ) : ℝ) ^ σ)⁻¹ :=
    inv_strictAnti₀ hp1 hp12
  linarith

/-- **Mean-Value Norm Bound on Paired Eta Terms (`‖(2k+1)^(-s) - (2k+2)^(-s)‖ ≤ ‖s‖ * (2k+1)^(-s.re - 1)`):**
Proves unconditionally for `0 < s.re` via `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
that each paired eta term decays like `(2k+1)^(-s.re - 1)`. -/
theorem norm_dirichletEtaPairTerm_le
    {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖dirichletEtaPairTerm k s‖ ≤
      ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  unfold dirichletEtaPairTerm
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by
    unfold a b
    exact_mod_cast (show 2 * k + 1 ≤ 2 * k + 2 by omega)
  let φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt φ ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc a b) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have h_ofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt
    have h_cpow : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (Or.inl (by simpa using ht_pos))
    have hcomp := h_cpow.comp t h_ofReal
    rw [mul_one] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc a b,
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, neg_re, one_re]
    have hneg_eq : -s.re - 1 = -(s.re + 1) := by ring
    rw [hneg_eq, Real.rpow_neg ht_pos.le, Real.rpow_neg ha_pos.le]
    have hpa : 0 < a ^ (s.re + 1) := Real.rpow_pos_of_pos ha_pos (s.re + 1)
    have hle : a ^ (s.re + 1) ≤ t ^ (s.re + 1) :=
      Real.rpow_le_rpow ha_pos.le ht.1 (by linarith)
    have hrpow_le : (t ^ (s.re + 1))⁻¹ ≤ (a ^ (s.re + 1))⁻¹ :=
      inv_anti₀ hpa hle
    exact mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg s)
  have hmvt :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    unfold a b
    have hdiff : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by
      push_cast; ring
    rw [hdiff, Real.norm_eq_abs, abs_one]
  rw [hba, mul_one, norm_sub_rev] at hmvt
  simpa [φ, a, b] using hmvt

/-- **Unconditional Convergence of `dirichletEta s` on the Entire Open Half-Plane `0 < s.re`:** -/
theorem summable_dirichletEtaPairTerm
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => dirichletEtaPairTerm k s) := by
  have hp : 1 < s.re + 1 := by linarith
  have h_pseries : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have h_shift : Summable (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (s.re + 1))⁻¹) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      dsimp only at h
      omega
    exact h_pseries.comp_injective hinj
  have h_dom : Summable (fun k : ℕ => ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
    have heq : (fun k : ℕ => ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) =
        (fun k : ℕ => ‖s‖ * (((2 * k + 1 : ℕ) : ℝ) ^ (s.re + 1))⁻¹) := by
      ext k
      congr 1
      have hneg : -s.re - 1 = -(s.re + 1) := by ring
      rw [hneg, Real.rpow_neg (by positivity)]
    rw [heq]
    exact h_shift.mul_left ‖s‖
  exact Summable.of_norm_bounded h_dom (norm_dirichletEtaPairTerm_le hs)

/-- **Strict Positivity of `dirichletEta (σ : ℂ)` for All Real `σ > 0`:** -/
theorem dirichletEta_ofReal_re_pos
    {σ : ℝ} (hσ : 0 < σ) :
    0 < (dirichletEta (σ : ℂ)).re := by
  unfold dirichletEta
  have hsum := summable_dirichletEtaPairTerm (s := (σ : ℂ)) (by simpa using hσ)
  rw [Complex.re_tsum hsum]
  exact (Complex.reCLM.summable hsum).tsum_pos
    (fun k => (dirichletEtaPairTerm_ofReal_pos hσ k).2.le)
    0
    (dirichletEtaPairTerm_ofReal_pos hσ 0).2

/-- **Euler-Factor Eta Identity on `1 < s.re` (`(1 - 2^(1 - s)) * ζ(s) = η(s)`):**
Proves unconditionally from `LSeriesHasSum_one` and `tsum_even_add_odd`
that `(1 - (2 : ℂ)^(1 - s)) * riemannZeta s = dirichletEta s` for every `s : ℂ`
with `1 < s.re`. -/
theorem one_sub_two_pow_mul_riemannZeta_eq_dirichletEta_of_one_lt_re
    {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = dirichletEta s := by
  have hzeta_hasSum : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    have hL : HasSum (LSeries.term 1 s) (riemannZeta s) := LSeriesHasSum_one hs
    have hL' : HasSum (LSeries.term 1 s) (riemannZeta s + ∑ i ∈ Finset.range 1, LSeries.term 1 s i) := by
      simpa [LSeries.term] using hL
    have hL1 := (hasSum_nat_add_iff 1).mpr hL'
    simpa [LSeries.term, Nat.add_comm, Complex.cpow_neg] using hL1
  have hzeta_summable : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    ⟨riemannZeta s, hzeta_hasSum⟩
  have hzeta_tsum : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s :=
    hzeta_hasSum.tsum_eq
  have heven : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hzeta_summable.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hzeta_summable.comp_injective (fun a b h => by omega)
  have heven_odd :
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
        (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
    rw [← heven.tsum_add hodd, ← hzeta_tsum]
    have ht1 : Filter.Tendsto
        (fun M : ℕ => ∑ k ∈ Finset.range M,
          (((2 * k + 1 : ℕ) : ℂ) ^ (-s) + ((2 * k + 2 : ℕ) : ℂ) ^ (-s)))
        Filter.atTop
        (nhds (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) ^ (-s) + ((2 * k + 2 : ℕ) : ℂ) ^ (-s)))) :=
      (heven.add hodd).hasSum.tendsto_sum_nat
    rw [hzeta_tsum]
    have ht2 : Filter.Tendsto
        (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), ((n + 1 : ℕ) : ℂ) ^ (-s))
        Filter.atTop
        (nhds (riemannZeta s)) :=
      hzeta_hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩)
    have hfin :
        (fun M : ℕ => ∑ k ∈ Finset.range M,
          (((2 * k + 1 : ℕ) : ℂ) ^ (-s) + ((2 * k + 2 : ℕ) : ℂ) ^ (-s))) =
        (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      ext M
      induction M with
      | zero => simp
      | succ m ih =>
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [Finset.sum_range_succ, ih, h2m, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rw [hfin] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hterm_scale :
      ∀ k : ℕ, (2 : ℂ) ^ (-s) * ((k + 1 : ℕ) : ℂ) ^ (-s) =
        ((2 * k + 2 : ℕ) : ℂ) ^ (-s) := by
    intro k
    have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
    have hk_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have hcpow := Complex.ofReal_mul_cpow (b := ((k + 1 : ℕ) : ℝ)) h2_nonneg (-s)
    simp only [Complex.ofReal_ofNat] at hcpow
    simp only [Complex.ofReal_natCast] at hcpow
    have h2k2 : (2 : ℂ) * ((k + 1 : ℕ) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [h2k2] at hcpow
    exact hcpow.symm
  have htwo_pow_zeta :
      (2 : ℂ) ^ (1 - s) * riemannZeta s =
        2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) := by
    have h2_1s : (2 : ℂ) ^ (1 - s) = (2 : ℂ) * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [h2_1s, mul_assoc, ← hzeta_tsum, ← tsum_mul_left]
    congr 1
    exact tsum_congr hterm_scale
  unfold dirichletEta dirichletEtaPairTerm
  rw [heven.tsum_sub hodd]
  calc (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s
      = riemannZeta s - (2 : ℂ) ^ (1 - s) * riemannZeta s := by ring
    _ = ((∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
          (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s))) -
          (2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
        rw [heven_odd, htwo_pow_zeta]
    _ = (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) -
          (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by ring

/-- **Holomorphicity of Each Paired Eta Term (`Differentiable ℂ (dirichletEtaPairTerm k)`):** -/
theorem differentiable_dirichletEtaPairTerm (k : ℕ) :
    Differentiable ℂ (dirichletEtaPairTerm k) := by
  intro s
  unfold dirichletEtaPairTerm
  have h1_ne : (((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (((2 * k + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h1_ne)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h2_ne)
  exact hd1.sub hd2

/-- **Holomorphicity of `dirichletEta` on the Open Half-Plane `{s : ℂ | 0 < s.re}`:**
Proves via `differentiableOn_tsum_of_summable_norm` on balls `Metric.ball s₀ (s₀.re / 2)`
and `DifferentiableOn.analyticOnNhd` that `dirichletEta` is holomorphic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_dirichletEta :
    AnalyticOnNhd ℂ dirichletEta {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2
  have hr_pos : 0 < r := half_pos hs₀_pos
  set M_const : ℝ := ‖s₀‖ + r
  have hM_nonneg : 0 ≤ M_const := by unfold M_const; positivity
  have hp_summable : Summable (fun k : ℕ => M_const * ((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
    have hp : 1 < r + 1 := by linarith
    have h_pseries : Summable (fun n : ℕ => ((n : ℝ) ^ (r + 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h; dsimp only at h; omega
    have h_shift := h_pseries.comp_injective hinj
    have heq : (fun k : ℕ => M_const * ((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)) =
        (fun k : ℕ => M_const * (((2 * k + 1 : ℕ) : ℝ) ^ (r + 1))⁻¹) := by
      ext k
      congr 1
      have hneg : -r - 1 = -(r + 1) := by ring
      rw [hneg, Real.rpow_neg (by positivity)]
    rw [heq]
    exact h_shift.mul_left M_const
  have hdiff_ball : DifferentiableOn ℂ dirichletEta (Metric.ball s₀ r) := by
    change DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, dirichletEtaPairTerm k s) (Metric.ball s₀ r)
    refine differentiableOn_tsum_of_summable_norm hp_summable
      (fun k => (differentiable_dirichletEtaPairTerm k).differentiableOn)
      Metric.isOpen_ball ?_
    intro k s hs
    have hs_re : r < s.re := by
      rw [Metric.mem_ball, Complex.dist_eq] at hs
      have habs : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      rw [sub_re, abs_le] at habs
      have hr_eq : r = s₀.re / 2 := rfl
      linarith
    have hnorm_s : ‖s‖ ≤ M_const := by
      rw [Metric.mem_ball] at hs
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := by linarith [show ‖s - s₀‖ = dist s s₀ from (Complex.dist_eq s s₀).symm]
        _ = M_const := by unfold M_const; ring
    have ha_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have ha_ge1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
    have hrpow_le : ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤
        ((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1) :=
      Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith)
    calc ‖dirichletEtaPairTerm k s‖
        ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
          norm_dirichletEtaPairTerm_le (by linarith) k
      _ ≤ M_const * ((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1) :=
          mul_le_mul hnorm_s hrpow_le (Real.rpow_nonneg ha_pos.le _) hM_nonneg
  exact (hdiff_ball s₀ (Metric.mem_ball_self hr_pos)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)) |>.differentiableWithinAt

/-- **Connectedness of the Punctured Right Half-Plane `{s : ℂ | 0 < s.re} \ {1}`:**
Proves `IsPreconnected` directly by connecting any point `a ∈ U` either to
`w₊ = 2 + I` (when `0 ≤ a.im`) or `w₋ = 2 - I` (when `a.im < 0`), and connecting
`w₊` to `w₋` along `Re(z) = 2`, then taking `IsPreconnected.sUnion` over `pathSet '' U`. -/
theorem isPreconnected_rightHalfPlane_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  let wp : ℂ := 2 + Complex.I
  let wm : ℂ := 2 - Complex.I
  have hwp : wp ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (2 + Complex.I).re
      simp [Complex.re_ofNat]
    · intro h
      rw [Set.mem_singleton_iff] at h
      have him := congr_arg Complex.im h
      simp [wp, Complex.im_ofNat] at him
  have hwm : wm ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (2 - Complex.I).re
      simp [Complex.re_ofNat]
    · intro h
      rw [Set.mem_singleton_iff] at h
      have him := congr_arg Complex.im h
      simp [wm, Complex.im_ofNat] at him
  have hseg_p : ∀ a ∈ U, 0 ≤ a.im → segment ℝ a wp ⊆ U := by
    intro a ha haim z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨?_, ?_⟩
    · change 0 < ((1 - t) • a + t • wp).re
      simp only [add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, wp, Complex.add_re, Complex.re_ofNat,
        Complex.I_re, add_zero]
      have ha_re : 0 < a.re := ha.1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp; exact ha_re
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp
        · nlinarith
    · intro h1
      rw [Set.mem_singleton_iff] at h1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp at h1; exact ha.2 (Set.mem_singleton_iff.mpr h1)
      · have him_eq : ((1 - t) • a + t • wp).im = (1 : ℂ).im := congr_arg Complex.im h1
        simp only [add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, wp, Complex.add_im, Complex.im_ofNat,
          Complex.I_im, Complex.one_im] at him_eq
        have : 0 ≤ (1 - t) * a.im := mul_nonneg (by linarith [ht.2]) haim
        linarith
  have hseg_m : ∀ a ∈ U, a.im < 0 → segment ℝ a wm ⊆ U := by
    intro a ha haim z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨?_, ?_⟩
    · change 0 < ((1 - t) • a + t • wm).re
      simp only [add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, wm, Complex.sub_re, Complex.re_ofNat,
        Complex.I_re, sub_zero]
      have ha_re : 0 < a.re := ha.1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp; exact ha_re
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp
        · nlinarith
    · intro h1
      rw [Set.mem_singleton_iff] at h1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp at h1; exact ha.2 (Set.mem_singleton_iff.mpr h1)
      · have him_eq : ((1 - t) • a + t • wm).im = (1 : ℂ).im := congr_arg Complex.im h1
        simp only [add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, wm, Complex.sub_im, Complex.im_ofNat,
          Complex.I_im, Complex.one_im] at him_eq
        have : (1 - t) * a.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) haim.le
        linarith
  have hseg_pm : segment ℝ wp wm ⊆ U := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨?_, ?_⟩
    · change 0 < ((1 - t) • wp + t • wm).re
      simp only [add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, wp, wm, Complex.add_re, Complex.sub_re,
        Complex.re_ofNat, Complex.I_re, add_zero, sub_zero]
      linarith
    · intro h1
      rw [Set.mem_singleton_iff] at h1
      have hre_eq : ((1 - t) • wp + t • wm).re = (1 : ℂ).re := congr_arg Complex.re h1
      simp only [add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, wp, wm, Complex.add_re, Complex.sub_re,
        Complex.re_ofNat, Complex.I_re, add_zero, sub_zero, Complex.one_re] at hre_eq
      linarith
  let pathSet : ℂ → Set ℂ := fun a =>
    if 0 ≤ a.im then segment ℝ a wp else segment ℝ a wm ∪ segment ℝ wp wm
  have hpath_conn : ∀ a ∈ U, IsPreconnected (pathSet a) := by
    intro a _
    unfold pathSet
    split_ifs with haim
    · exact (convex_segment a wp).isPreconnected
    · exact IsPreconnected.union (x := wm)
        (right_mem_segment ℝ a wm) (right_mem_segment ℝ wp wm)
        (convex_segment a wm).isPreconnected (convex_segment wp wm).isPreconnected
  have hpath_sub : ∀ a ∈ U, pathSet a ⊆ U := by
    intro a ha
    unfold pathSet
    split_ifs with haim
    · exact hseg_p a ha haim
    · push Not at haim
      exact Set.union_subset (hseg_m a ha haim) hseg_pm
  have hpath_mem_a : ∀ a ∈ U, a ∈ pathSet a := by
    intro a _
    unfold pathSet
    split_ifs
    · exact left_mem_segment ℝ a wp
    · exact Or.inl (left_mem_segment ℝ a wm)
  have hpath_mem_wp : ∀ a ∈ U, wp ∈ pathSet a := by
    intro a _
    unfold pathSet
    split_ifs
    · exact right_mem_segment ℝ a wp
    · exact Or.inr (left_mem_segment ℝ wp wm)
  have hU_eq : U = ⋃₀ (pathSet '' U) := by
    ext z
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun hz => ⟨z, hz, hpath_mem_a z hz⟩, fun ⟨a, ha, hz⟩ => hpath_sub a ha hz⟩
  change IsPreconnected U
  rw [hU_eq]
  refine isPreconnected_sUnion (x := wp) (c := pathSet '' U) ?_ ?_
  · rintro S ⟨a, ha, rfl⟩
    exact hpath_mem_wp a ha
  · rintro S ⟨a, ha, rfl⟩
    exact hpath_conn a ha

/-- **Unconditional Analytic Identity on the Punctured Right Half-Plane:** -/
theorem one_sub_two_pow_mul_riemannZeta_eq_dirichletEta
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = dirichletEta s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  let lhs : ℂ → ℂ := fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hlhs_an : AnalyticOnNhd ℂ lhs U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hzeta_diff : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz.2
    have h1w : DifferentiableAt ℂ (fun u : ℂ => 1 - u) z :=
      (differentiableAt_const 1).sub differentiableAt_id
    have hpow_diff : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z :=
      (differentiableAt_const 1).sub (h1w.const_cpow (Or.inl (by norm_num)))
    exact (hpow_diff.mul hzeta_diff).differentiableWithinAt
  have hrhs_an : AnalyticOnNhd ℂ dirichletEta U := fun z hz =>
    analyticOnNhd_dirichletEta z hz.1
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (2 : ℂ).re; norm_num
    · norm_num
  have hev : lhs =ᶠ[nhds (2 : ℂ)] dirichletEta := by
    have hopen_gt1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_gt1 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by change 1 < (2 : ℂ).re; norm_num
    filter_upwards [hopen_gt1.mem_nhds h2_gt1] with z hz
    exact one_sub_two_pow_mul_riemannZeta_eq_dirichletEta_of_one_lt_re hz
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an
    isPreconnected_rightHalfPlane_diff_one h2_mem hev ⟨hs, hs1⟩

/-- **Real-Interval Nonvanishing Predicate (`∀ σ ∈ (0, 1), riemannZeta (σ : ℂ) ≠ 0`):** -/
def RealIntervalZetaNonvanishing : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0

/-- **Unconditional Real-Interval Nonvanishing Theorem (`Target 1` — Zero Arguments!):** -/
theorem realIntervalZetaNonvanishing : RealIntervalZetaNonvanishing := by
  intro σ h0 h1 hz
  have hσ_ne1 : (σ : ℂ) ≠ 1 := by
    intro h
    have hre : σ = 1 := by simpa using congr_arg Complex.re h
    linarith
  have hid := one_sub_two_pow_mul_riemannZeta_eq_dirichletEta (by simpa using h0) hσ_ne1
  rw [hz, mul_zero] at hid
  have hpos := dirichletEta_ofReal_re_pos h0
  rw [← hid] at hpos
  simp at hpos

/-- **Critical-Strip Zero Vertical Separation (`0 < ρ.re < 1 → ζ(ρ) = 0 → ρ.im ≠ 0` — Argument-Free!):** -/
theorem critical_strip_zero_im_ne_zero
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ρ.im ≠ 0 := by
  intro him
  have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl him
  rw [hreal] at hz
  exact realIntervalZetaNonvanishing ρ.re h0 h1 hz

theorem critical_strip_zero_abs_im_pos
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    0 < |ρ.im| :=
  abs_pos.mpr (critical_strip_zero_im_ne_zero h0 h1 hz)

end GeometricSingularityLoop
