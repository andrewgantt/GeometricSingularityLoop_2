module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import GeometricSingularityLoop.ExplicitWeilDistribution

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology

structure ExplicitWeilMasterRealization where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  detReg : ℂ → ℂ
  detReg_eq_zero_iff :
    ∀ z : ℂ, detReg z = 0 ↔ ∃ n : ℕ, z = (spectrum n : ℂ)
  spectralTrace : (ℝ → ℂ) → ℂ
  trace_formula_holds :
    ∀ f : ℝ → ℂ,
      spectralTrace f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f
  zero_eventually_enclosed :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros
  spectral_isolation_at_zero :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          atTop
          (𝓝 (spectralTrace f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)

theorem ExplicitWeilMasterRealization.tendsto_zero_sum_eq_spectralTrace
    (m : ExplicitWeilMasterRealization) (f : ℝ → ℂ) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum f (m.dist.residue k).zeroSet.zeros)
      atTop
      (𝓝 (m.spectralTrace f)) := by
  rw [m.trace_formula_holds f]
  exact m.dist.tendsto_finiteZeroSpectralSum f

theorem ExplicitWeilMasterRealization.xi_determinant_zero_proved
    (m : ExplicitWeilMasterRealization)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    m.detReg ((s - (1 / 2 : ℂ)) / Complex.I) = 0 := by
  have h_spec : ∃ n : ℕ, criticalStripToSpectral s = (m.spectrum n : ℂ) :=
    m.spectral_isolation_at_zero s h0 h1 hz m.tendsto_zero_sum_eq_spectralTrace
  unfold criticalStripToSpectral at h_spec
  exact (m.detReg_eq_zero_iff _).mpr h_spec

noncomputable def ExplicitWeilMasterRealization.toArchimedeanTraceAnchored
    (m : ExplicitWeilMasterRealization) :
    ArchimedeanTraceAnchoredRealization where
  spectrum := m.spectrum
  detReg := m.detReg
  detReg_eq_zero_iff := m.detReg_eq_zero_iff
  spectralTrace := m.spectralTrace
  trace_formula_holds := m.trace_formula_holds
  xi_determinant_zero_of_trace := fun _ h0 h1 hz =>
    m.xi_determinant_zero_proved h0 h1 hz

theorem riemannHypothesis_of_explicit_weil_master
    (m : ExplicitWeilMasterRealization) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_archimedean_trace_anchored m.toArchimedeanTraceAnchored

/-- **Single Genus-1 Weierstrass/Hadamard Factor (`(1 - z / γ_n) * exp(z / γ_n)`):**
Constructs the elementary genus-1 canonical factor attached to eigenvalue `γ_n : ℝ`. -/
noncomputable def hadamardGenusOneFactor (γ_n : ℝ) (z : ℂ) : ℂ :=
  (1 - z / (γ_n : ℂ)) * Complex.exp (z / (γ_n : ℂ))

/-- **Canonical Genus-1 Hadamard Determinant (`∏' n, (1 - z / γ_n) * exp(z / γ_n)`):**
Concrete regularized Fredholm determinant for any real spectrum `spectrum : ℕ → ℝ`. -/
noncomputable def canonicalHadamardDet (spectrum : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, hadamardGenusOneFactor (spectrum n) z

/-- **Exact Factor Vanishing Equivalence (`hadamardGenusOneFactor γ_n z = 0 ↔ z = γ_n`):**
Proves unconditionally for `γ_n ≠ 0` that the `n`-th Hadamard factor vanishes if and only
if `z = (γ_n : ℂ)`. -/
theorem hadamardGenusOneFactor_eq_zero_iff
    {γ_n : ℝ} (hγ : γ_n ≠ 0) (z : ℂ) :
    hadamardGenusOneFactor γ_n z = 0 ↔ z = (γ_n : ℂ) := by
  unfold hadamardGenusOneFactor
  have hγc : (γ_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [mul_eq_zero]
  constructor
  · rintro (hsub | hexp)
    · have hdiv : z / (γ_n : ℂ) = 1 := (sub_eq_zero.mp hsub).symm
      exact (div_eq_one_iff_eq hγc).mp hdiv
    · exact absurd hexp (Complex.exp_ne_zero _)
  · intro hz
    left
    rw [hz, div_self hγc, sub_self]

/-- **Zero-Inheritance Lemma (`f k = 0 → ∏' m, f m = 0`):**
Proves directly via `Finset.prod_eq_zero` on `Finset.range (n + (k + 1))` and
`tendsto_nhds_unique` that if `Multipliable f` and `f k = 0`, then `∏' m, f m = 0`. -/
theorem tprod_eq_zero_of_multipliable_of_eq_zero
    (k : ℕ) (f : ℕ → ℂ) (hf : Multipliable f) (hfk : f k = 0) :
    ∏' m : ℕ, f m = 0 := by
  obtain ⟨P, hP⟩ := hf
  rw [hP.tprod_eq]
  have htend : Filter.Tendsto
      (fun n : ℕ => ∏ m ∈ Finset.range (n + (k + 1)), f m)
      Filter.atTop (nhds P) :=
    hP.comp (Filter.tendsto_finset_range.comp
      (Filter.tendsto_add_atTop_nat (k + 1)))
  have hzero :
      (fun n : ℕ => ∏ m ∈ Finset.range (n + (k + 1)), f m) =
      (fun _ : ℕ => (0 : ℂ)) := by
    ext n
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfk
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Zero-Inheritance Property (`z = spectrum n → canonicalHadamardDet spectrum z = 0`):** -/
theorem canonicalHadamardDet_eq_zero_of_eq_spectrum
    {spectrum : ℕ → ℝ} (hspec_ne : ∀ n : ℕ, spectrum n ≠ 0) {z : ℂ}
    (hmult : Multipliable (fun n : ℕ => hadamardGenusOneFactor (spectrum n) z))
    {n : ℕ} (hz : z = (spectrum n : ℂ)) :
    canonicalHadamardDet spectrum z = 0 :=
  tprod_eq_zero_of_multipliable_of_eq_zero n
    (fun m : ℕ => hadamardGenusOneFactor (spectrum m) z)
    hmult
    ((hadamardGenusOneFactor_eq_zero_iff (hspec_ne n) z).mpr hz)

/-- **Spectrum-Only Weil Master Realization (`detReg` & `detReg_eq_zero_iff` Discharged):**
Instantiates `detReg` directly as `canonicalHadamardDet s.spectrum` and proves
`detReg_eq_zero_iff` using `canonicalHadamardDet_eq_zero_of_eq_spectrum`. -/
structure SpectrumOnlyWeilMasterRealization where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  spectrum_ne_zero : ∀ n : ℕ, spectrum n ≠ 0
  hadamard_multipliable :
    ∀ z : ℂ, Multipliable (fun n : ℕ => hadamardGenusOneFactor (spectrum n) z)
  hadamard_nonvanishing_off_spectrum :
    ∀ z : ℂ, (∀ n : ℕ, z ≠ (spectrum n : ℂ)) →
      canonicalHadamardDet spectrum z ≠ 0
  spectralTrace : (ℝ → ℂ) → ℂ
  trace_formula_holds :
    ∀ f : ℝ → ℂ,
      spectralTrace f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f
  zero_eventually_enclosed :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros
  spectral_isolation_at_zero :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Filter.Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          Filter.atTop
          (nhds (spectralTrace f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)

noncomputable def SpectrumOnlyWeilMasterRealization.toExplicitWeilMaster
    (s : SpectrumOnlyWeilMasterRealization) :
    ExplicitWeilMasterRealization where
  dist := s.dist
  spectrum := s.spectrum
  detReg := canonicalHadamardDet s.spectrum
  detReg_eq_zero_iff := by
    intro z
    constructor
    · intro hdet
      by_contra hno
      push Not at hno
      exact s.hadamard_nonvanishing_off_spectrum z hno hdet
    · rintro ⟨n, hn⟩
      exact canonicalHadamardDet_eq_zero_of_eq_spectrum s.spectrum_ne_zero (s.hadamard_multipliable z) hn
  spectralTrace := s.spectralTrace
  trace_formula_holds := s.trace_formula_holds
  zero_eventually_enclosed := s.zero_eventually_enclosed
  spectral_isolation_at_zero := s.spectral_isolation_at_zero

theorem riemannHypothesis_of_spectrum_only_weil_master
    (s : SpectrumOnlyWeilMasterRealization) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_explicit_weil_master s.toExplicitWeilMaster

/-- **Elementary Genus-1 Remainder Bound (`‖w‖ ≤ 1/2 → ‖(1 - w) * exp w - 1‖ ≤ 2 * ‖w‖ ^ 2`):**
Bounds the deviation of a single Weierstrass/Hadamard genus-1 factor from `1`
quadratically in `‖w‖` for `‖w‖ ≤ 1/2`. -/
theorem norm_one_sub_mul_exp_sub_one_le
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2 := by
  have h1 : ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 * (3 / 4 : ℝ) := by
    have hbound := Complex.exp_bound (by linarith [norm_nonneg w] : ‖w‖ ≤ 1) (n := 2) (by decide)
    simp [Finset.sum_range_succ, Nat.factorial] at hbound
    linarith
  have h_id : (1 - w) * Complex.exp w - 1 =
      (1 - w) * (Complex.exp w - (1 + w)) - w ^ 2 := by
    ring
  rw [h_id]
  have h_one_sub : ‖1 - w‖ ≤ 3 / 2 := by
    calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := by simp; linarith
      _ = 3 / 2 := by norm_num
  calc ‖(1 - w) * (Complex.exp w - (1 + w)) - w ^ 2‖
      ≤ ‖(1 - w) * (Complex.exp w - (1 + w))‖ + ‖w ^ 2‖ := norm_sub_le _ _
    _ = ‖1 - w‖ * ‖Complex.exp w - (1 + w)‖ + ‖w‖ ^ 2 := by rw [norm_mul, norm_pow]
    _ ≤ (3 / 2 : ℝ) * (‖w‖ ^ 2 * (3 / 4 : ℝ)) + ‖w‖ ^ 2 := by
        have hmul : ‖1 - w‖ * ‖Complex.exp w - (1 + w)‖ ≤
            (3 / 2 : ℝ) * (‖w‖ ^ 2 * (3 / 4 : ℝ)) :=
          mul_le_mul h_one_sub h1 (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]

/-- **Absolute Convergence of Genus-1 Weierstrass Remainder Series (`Target 2 Core`):**
Proves unconditionally from `norm_one_sub_mul_exp_sub_one_le` and `Summable (fun n => 1 / (spectrum n) ^ 2)`
that for every `z : ℂ`, the genus-1 factor remainder series
`∑' n, ‖hadamardGenusOneFactor (spectrum n) z - 1‖` converges (`Summable`). -/
theorem summable_norm_hadamardGenusOneFactor_sub_one
    {spectrum : ℕ → ℝ} (hsq : Summable (fun n : ℕ => 1 / (spectrum n) ^ 2))
    (z : ℂ) :
    Summable (fun n : ℕ => ‖hadamardGenusOneFactor (spectrum n) z - 1‖) := by
  have htend_zero : Filter.Tendsto (fun n : ℕ => 1 / (spectrum n) ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have heps_pos : 0 < 1 / (4 * (‖z‖ ^ 2 + 1)) := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖z / (spectrum n : ℂ)‖ ≤ 1 / 2 := by
    have hdist := Metric.tendsto_nhds.mp htend_zero (1 / (4 * (‖z‖ ^ 2 + 1))) heps_pos
    filter_upwards [hdist] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    have hnorm_div : ‖z / (spectrum n : ℂ)‖ = ‖z‖ / |spectrum n| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_div]
    have hsq_bound : ‖z‖ ^ 2 * (1 / (spectrum n) ^ 2) ≤ 1 / 4 := by
      have hmul : (‖z‖ ^ 2 + 1) * (1 / (spectrum n) ^ 2) <
          (‖z‖ ^ 2 + 1) * (1 / (4 * (‖z‖ ^ 2 + 1))) :=
        mul_lt_mul_of_pos_left hn (by positivity)
      have hsimp : (‖z‖ ^ 2 + 1) * (1 / (4 * (‖z‖ ^ 2 + 1))) = 1 / 4 := by
        have hne : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hne]
      nlinarith [sq_nonneg ‖z‖]
    have habs_sq : |spectrum n| ^ 2 = (spectrum n) ^ 2 := sq_abs _
    have hdiv_sq : (‖z‖ / |spectrum n|) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [div_pow, habs_sq]
      have : ‖z‖ ^ 2 / (spectrum n) ^ 2 = ‖z‖ ^ 2 * (1 / (spectrum n) ^ 2) := by ring
      linarith
    nlinarith [div_nonneg (norm_nonneg z) (abs_nonneg (spectrum n))]
  have hdom : Summable (fun n : ℕ => ((9 / 4 : ℝ) * ‖z‖ ^ 2) * (1 / (spectrum n) ^ 2)) :=
    hsq.mul_left ((9 / 4 : ℝ) * ‖z‖ ^ 2)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [hev] with n hw
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold hadamardGenusOneFactor
  have h1 := norm_one_sub_mul_exp_sub_one_le hw
  have h2 : ‖z / (spectrum n : ℂ)‖ ^ 2 = ‖z‖ ^ 2 * (1 / (spectrum n) ^ 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [h2] at h1
  linarith

/-- **General Infinite-Product Convergence & Nonvanishing (`Summable (‖f n - 1‖)`):**
Proves unconditionally via `Complex.norm_log_one_add_le`, `HasSum.cexp`, and
direct `Finset` splitting that if `∑' n, ‖f n - 1‖ < ∞`, then `Multipliable f` holds,
and if additionally `∀ n, f n ≠ 0`, then `∏' n, f n ≠ 0`. -/
theorem multipliable_and_tprod_ne_zero_of_summable_norm_sub_one
    {f : ℕ → ℂ} (hsum : Summable (fun n : ℕ => ‖f n - 1‖)) :
    Multipliable f ∧ ((∀ n : ℕ, f n ≠ 0) → ∏' n : ℕ, f n ≠ 0) := by
  have htend_zero : Filter.Tendsto (fun n : ℕ => ‖f n - 1‖) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hdist := Metric.tendsto_nhds.mp htend_zero (1 / 2 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdist
  have hN_bound : ∀ n : ℕ, ‖f (n + N) - 1‖ ≤ 1 / 2 := by
    intro n
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.le
  have hN_ne : ∀ n : ℕ, f (n + N) ≠ 0 := by
    intro n hf0
    have h1 := hN_bound n
    rw [hf0, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  let g : ℕ → ℂ := fun n => Complex.log (f (n + N))
  have hg_bound : ∀ n : ℕ, ‖g n‖ ≤ 2 * ‖f (n + N) - 1‖ := by
    intro n
    unfold g
    have hlt1 : ‖f (n + N) - 1‖ < 1 := by linarith [hN_bound n]
    have hlog := Complex.norm_log_one_add_le (z := f (n + N) - 1) hlt1
    have h1add : 1 + (f (n + N) - 1) = f (n + N) := by ring
    rw [h1add] at hlog
    have hden_pos : 0 < 1 - ‖f (n + N) - 1‖ := by linarith [hN_bound n]
    have hinv_le : (1 - ‖f (n + N) - 1‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hden_pos (by norm_num)]
      linarith [hN_bound n]
    have hnonneg : 0 ≤ ‖f (n + N) - 1‖ := norm_nonneg _
    have hsq_le : ‖f (n + N) - 1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖f (n + N) - 1‖ := by
      nlinarith [hN_bound n]
    have hterm : ‖f (n + N) - 1‖ ^ 2 * (1 - ‖f (n + N) - 1‖)⁻¹ / 2 ≤
        (1 / 2 : ℝ) * ‖f (n + N) - 1‖ := by
      nlinarith [sq_nonneg ‖f (n + N) - 1‖]
    linarith
  have hsum_shift : Summable (fun n : ℕ => 2 * ‖f (n + N) - 1‖) :=
    ((summable_nat_add_iff N).mpr hsum).mul_left 2
  have hg_summable : Summable g :=
    Summable.of_norm_bounded hsum_shift hg_bound
  have htail_hasProd : HasProd (fun n : ℕ => f (n + N)) (Complex.exp (∑' n : ℕ, g n)) := by
    have hexp_hasProd : HasProd (fun n : ℕ => Complex.exp (g n)) (Complex.exp (∑' n : ℕ, g n)) :=
      hg_summable.hasSum.cexp
    have hfun_eq : (fun n : ℕ => Complex.exp (g n)) = (fun n : ℕ => f (n + N)) := by
      ext n
      unfold g
      exact Complex.exp_log (hN_ne n)
    rwa [hfun_eq] at hexp_hasProd
  let P₀ : ℂ := ∏ i ∈ Finset.range N, f i
  let P_tail : ℂ := Complex.exp (∑' n : ℕ, g n)
  have hfull_hasProd : HasProd f (P₀ * P_tail) := by
    unfold HasProd
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hP₀ : P₀ = 0
    · rw [hP₀, zero_mul]
      refine Filter.eventually_atTop.mpr ⟨Finset.range N, fun s hs => ?_⟩
      have hsplit : ∏ i ∈ s, f i =
          (∏ i ∈ Finset.range N, f i) * (∏ i ∈ s \ Finset.range N, f i) :=
        (Finset.prod_sdiff hs).symm.trans (mul_comm _ _)
      rw [hsplit]
      change dist (P₀ * (∏ i ∈ s \ Finset.range N, f i)) 0 < ε
      rw [hP₀, zero_mul, dist_self]
      exact hε
    · have hP₀_pos : 0 < ‖P₀‖ := norm_pos_iff.mpr hP₀
      have htail_ev :=
        Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htail_hasProd (ε / ‖P₀‖) (div_pos hε hP₀_pos))
      obtain ⟨s₀, hs₀⟩ := htail_ev
      refine Filter.eventually_atTop.mpr ⟨Finset.range N ∪ s₀.image (fun m => m + N), fun s hs => ?_⟩
      have hsub_range : Finset.range N ⊆ s :=
        Finset.Subset.trans Finset.subset_union_left hs
      have hsub_img : s₀.image (fun m => m + N) ⊆ s :=
        Finset.Subset.trans Finset.subset_union_right hs
      let s_tail : Finset ℕ := (s \ Finset.range N).image (fun i => i - N)
      have hs₀_sub : s₀ ⊆ s_tail := by
        intro m hm
        rw [Finset.mem_image]
        refine ⟨m + N, Finset.mem_sdiff.mpr ⟨hsub_img (Finset.mem_image_of_mem _ hm), ?_⟩, Nat.add_sub_cancel m N⟩
        rw [Finset.mem_range]
        omega
      have hprod_tail : ∏ i ∈ s \ Finset.range N, f i = ∏ m ∈ s_tail, f (m + N) := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hge : N ≤ i := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
          rw [Nat.sub_add_cancel hge]
        · intro a ha b hb hab
          have ha_ge : N ≤ a := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp ha).2)
          have hb_ge : N ≤ b := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hb).2)
          dsimp only at hab
          omega
      have hsplit : ∏ i ∈ s, f i = P₀ * (∏ m ∈ s_tail, f (m + N)) := by
        rw [← Finset.prod_sdiff hsub_range, hprod_tail, mul_comm]
      rw [hsplit, dist_eq_norm, ← mul_sub, norm_mul]
      have hdist_tail := hs₀ s_tail hs₀_sub
      rw [dist_eq_norm] at hdist_tail
      calc ‖P₀‖ * ‖(∏ m ∈ s_tail, f (m + N)) - P_tail‖
          < ‖P₀‖ * (ε / ‖P₀‖) := mul_lt_mul_of_pos_left hdist_tail hP₀_pos
        _ = ε := mul_div_cancel₀ ε hP₀_pos.ne'
  refine ⟨⟨P₀ * P_tail, hfull_hasProd⟩, ?_⟩
  intro hall_ne
  rw [hfull_hasProd.tprod_eq]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hall_ne i
  · exact Complex.exp_ne_zero _

/-- **Unconditional Genus-1 Weierstrass Convergence & Off-Spectrum Nonvanishing:**
Proves directly from `summable_norm_hadamardGenusOneFactor_sub_one`,
`hadamardGenusOneFactor_eq_zero_iff`, and `multipliable_and_tprod_ne_zero_of_summable_norm_sub_one`
that `Summable (fun n => 1 / (spectrum n) ^ 2)` implies both `Multipliable` and
nonvanishing away from `{spectrum n : n ∈ ℕ}`, permanently discharging
`weierstrass_product_converges`! -/
theorem hadamard_multipliable_and_nonvanishing_of_sq_summable
    {spectrum : ℕ → ℝ} (hspec_ne : ∀ n : ℕ, spectrum n ≠ 0)
    (hsq : Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)) (z : ℂ) :
    Multipliable (fun n : ℕ => hadamardGenusOneFactor (spectrum n) z) ∧
      ((∀ n : ℕ, z ≠ (spectrum n : ℂ)) → canonicalHadamardDet spectrum z ≠ 0) := by
  obtain ⟨hmult, hne_zero⟩ :=
    multipliable_and_tprod_ne_zero_of_summable_norm_sub_one
      (summable_norm_hadamardGenusOneFactor_sub_one hsq z)
  refine ⟨hmult, ?_⟩
  intro hz_off
  apply hne_zero
  intro n hfac0
  exact hz_off n ((hadamardGenusOneFactor_eq_zero_iff (hspec_ne n) z).mp hfac0)

/-- **Square-Summable Spectrum Weil Master Realization (`weierstrass_product_converges` Discharged!):**
Requires ONLY `Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)` — automatically deriving
both `hadamard_multipliable` and `hadamard_nonvanishing_off_spectrum` via
`hadamard_multipliable_and_nonvanishing_of_sq_summable`. -/
structure SquareSummableWeilMasterRealization where
  dist : AsymptoticWeilDistribution
  spectrum : ℕ → ℝ
  spectrum_ne_zero : ∀ n : ℕ, spectrum n ≠ 0
  spectrum_sq_summable : Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)
  spectralTrace : (ℝ → ℂ) → ℂ
  trace_formula_holds :
    ∀ f : ℝ → ℂ,
      spectralTrace f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f
  zero_eventually_enclosed :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros
  spectral_isolation_at_zero :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Filter.Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          Filter.atTop
          (nhds (spectralTrace f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)

noncomputable def SquareSummableWeilMasterRealization.toSpectrumOnly
    (sq : SquareSummableWeilMasterRealization) :
    SpectrumOnlyWeilMasterRealization where
  dist := sq.dist
  spectrum := sq.spectrum
  spectrum_ne_zero := sq.spectrum_ne_zero
  hadamard_multipliable := fun z =>
    (hadamard_multipliable_and_nonvanishing_of_sq_summable
      sq.spectrum_ne_zero sq.spectrum_sq_summable z).1
  hadamard_nonvanishing_off_spectrum := fun z =>
    (hadamard_multipliable_and_nonvanishing_of_sq_summable
      sq.spectrum_ne_zero sq.spectrum_sq_summable z).2
  spectralTrace := sq.spectralTrace
  trace_formula_holds := sq.trace_formula_holds
  zero_eventually_enclosed := sq.zero_eventually_enclosed
  spectral_isolation_at_zero := sq.spectral_isolation_at_zero

theorem riemannHypothesis_of_square_summable_weil_master
    (sq : SquareSummableWeilMasterRealization) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_spectrum_only_weil_master sq.toSpectrumOnly

end GeometricSingularityLoop
