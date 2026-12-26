module

public import GeometricSingularityLoop.LiCriterionGeneratingFunctionBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex Set Filter Topology Metric
open scoped NNReal ENNReal

/-- **Recentered Binomial Family `a_n * C(n, k) * c^(n - k) * w^k` (Real, Nonnegative Data):** -/
noncomputable def pringsheimTerm (a : ℕ → ℝ) (c w : ℝ) (k n : ℕ) : ℝ :=
  a n * (n.choose k : ℝ) * c ^ (n - k) * w ^ k

/-- **Complex Recentered Binomial Family:** -/
noncomputable def pringsheimTermC (a : ℕ → ℝ) (c : ℝ) (y : ℂ) (k n : ℕ) : ℂ :=
  (a n : ℂ) * (n.choose k : ℂ) * (c : ℂ) ^ (n - k) * y ^ k

/-- **Recentered Taylor Coefficient `b_k = ∑' n, a_n * C(n, k) * c^(n - k)`:** -/
noncomputable def pringsheimCoeff (a : ℕ → ℝ) (c : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, a n * (n.choose k : ℝ) * c ^ (n - k)

theorem pringsheimTerm_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c w : ℝ} (hc : 0 ≤ c)
    (hw : 0 ≤ w) (k n : ℕ) : 0 ≤ pringsheimTerm a c w k n := by
  unfold pringsheimTerm
  have := ha n
  positivity

theorem norm_pringsheimTermC {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c : ℝ} (hc : 0 ≤ c) (y : ℂ)
    (k n : ℕ) : ‖pringsheimTermC a c y k n‖ = pringsheimTerm a c ‖y‖ k n := by
  unfold pringsheimTermC pringsheimTerm
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (ha n), Real.norm_of_nonneg hc]

/-- **Binomial Row Identity (Real):** -/
theorem hasSum_pringsheimTerm_row (a : ℕ → ℝ) (c w : ℝ) (n : ℕ) :
    HasSum (fun k => pringsheimTerm a c w k n) (a n * (c + w) ^ n) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), pringsheimTerm a c w k n = a n * (c + w) ^ n := by
    rw [add_comm c w, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pringsheimTerm
    ring
  have h : HasSum (fun k => pringsheimTerm a c w k n)
      (∑ k ∈ Finset.range (n + 1), pringsheimTerm a c w k n) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by
      have hnk : n < k := by simpa [Finset.mem_range] using hk
      unfold pringsheimTerm
      rw [Nat.choose_eq_zero_of_lt hnk]
      simp)
  rwa [hsum] at h

/-- **Binomial Row Identity (Complex):** -/
theorem hasSum_pringsheimTermC_row (a : ℕ → ℝ) (c : ℝ) (y : ℂ) (n : ℕ) :
    HasSum (fun k => pringsheimTermC a c y k n) ((a n : ℂ) * ((c : ℂ) + y) ^ n) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), pringsheimTermC a c y k n =
      (a n : ℂ) * ((c : ℂ) + y) ^ n := by
    rw [add_comm (c : ℂ) y, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pringsheimTermC
    ring
  have h : HasSum (fun k => pringsheimTermC a c y k n)
      (∑ k ∈ Finset.range (n + 1), pringsheimTermC a c y k n) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by
      have hnk : n < k := by simpa [Finset.mem_range] using hk
      unfold pringsheimTermC
      rw [Nat.choose_eq_zero_of_lt hnk]
      simp)
  rwa [hsum] at h

/-- **Summability of the Real Recentered Binomial Family:** -/
theorem summable_pringsheimTerm {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c w : ℝ} (hc : 0 ≤ c)
    (hw : 0 ≤ w) (hs : Summable fun n => a n * (c + w) ^ n) :
    Summable (fun p : ℕ × ℕ => pringsheimTerm a c w p.1 p.2) := by
  have h1 : Summable (fun p : ℕ × ℕ => pringsheimTerm a c w p.2 p.1) := by
    rw [summable_prod_of_nonneg (fun p => pringsheimTerm_nonneg ha hc hw _ _)]
    refine ⟨fun n => (hasSum_pringsheimTerm_row a c w n).summable, ?_⟩
    exact hs.congr fun n => ((hasSum_pringsheimTerm_row a c w n).tsum_eq).symm
  exact h1.prod_symm

/-- **Each Recentered Column `n ↦ a_n C(n, k) c^(n-k)` is Summable:** -/
theorem summable_pringsheimRow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c w₀ : ℝ} (hc : 0 ≤ c)
    (hw₀ : 0 < w₀) (hs : Summable fun n => a n * (c + w₀) ^ n) (k : ℕ) :
    Summable (fun n : ℕ => a n * (n.choose k : ℝ) * c ^ (n - k)) := by
  have h := (summable_pringsheimTerm ha hc hw₀.le hs).prod_factor k
  have h2 := h.mul_right ((w₀ ^ k)⁻¹)
  refine h2.congr fun n => ?_
  have hne : w₀ ^ k ≠ 0 := pow_ne_zero _ hw₀.ne'
  unfold pringsheimTerm
  field_simp [hne]

/-- **Recentered Column Sum:** `∑' n, a_n C(n,k) c^(n-k) w^k = b_k * w^k`. -/
theorem tsum_pringsheimTerm_col (a : ℕ → ℝ) (c w : ℝ) (k : ℕ) :
    ∑' n : ℕ, pringsheimTerm a c w k n = pringsheimCoeff a c k * w ^ k := by
  unfold pringsheimTerm pringsheimCoeff
  exact tsum_mul_right

theorem pringsheimCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ pringsheimCoeff a c k := by
  unfold pringsheimCoeff
  refine tsum_nonneg fun n => ?_
  have := ha n
  positivity

/-- **Recentering of a Nonnegative Power Series (Complex):**
For `‖y‖ ≤ w₀`, `∑' k, b_k y^k = ∑' n, a_n (c + y)^n`. -/
theorem hasSum_recenter {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c w₀ : ℝ} (hc : 0 ≤ c)
    (hw₀ : 0 < w₀) (hs0 : Summable fun n => a n * (c + w₀) ^ n)
    {y : ℂ} (hy : ‖y‖ ≤ w₀) :
    HasSum (fun k : ℕ => (pringsheimCoeff a c k : ℂ) * y ^ k)
      (∑' n : ℕ, (a n : ℂ) * ((c : ℂ) + y) ^ n) := by
  have hs : Summable fun n => a n * (c + ‖y‖) ^ n := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs0
    · have := ha n
      positivity
    · have := ha n
      gcongr
  have hT : Summable (fun p : ℕ × ℕ => pringsheimTermC a c y p.1 p.2) :=
    Summable.of_norm_bounded (summable_pringsheimTerm ha hc (norm_nonneg y) hs) fun p =>
      le_of_eq (norm_pringsheimTermC ha hc y p.1 p.2)
  have hrow_real : ∀ k, HasSum (fun n : ℕ => a n * (n.choose k : ℝ) * c ^ (n - k))
      (pringsheimCoeff a c k) := fun k =>
    (summable_pringsheimRow ha hc hw₀ hs0 k).hasSum
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ => pringsheimTermC a c y k n)
      ((pringsheimCoeff a c k : ℂ) * y ^ k) := fun k => by
    have h : HasSum (fun n : ℕ => ((a n * (n.choose k : ℝ) * c ^ (n - k) : ℝ) : ℂ) * y ^ k)
        ((pringsheimCoeff a c k : ℂ) * y ^ k) :=
      (Complex.ofRealCLM.hasSum (hrow_real k)).mul_right (y ^ k)
    refine h.congr_fun fun n => ?_
    unfold pringsheimTermC
    push_cast
    ring
  have h1 := hT.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hT.hasSum).prod_fiberwise
    (fun n => hasSum_pringsheimTermC_row a c y n)
  rw [← h2.tsum_eq] at h1
  exact h1

/-- **PRINGSHEIM–VIVANTI THEOREM (Nonnegative Coefficients, Analytic Extension Past `r > 0`):**
If `∀ n, 0 ≤ a n`, `∑' n, a n * x ^ n` converges for all `0 ≤ x < r`, and on
`D(0, r) ∩ D(r, ε)` its complex sum agrees with a holomorphic function `g` on `D(r, ε)`,
then there exists `x > r` such that `Summable (fun n => a n * x ^ n)` (in particular,
`Summable (fun n => a n * r ^ n)`!). -/
theorem exists_summable_gt_of_analytic_extension
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x : ℝ, 0 ≤ x → x < r → Summable (fun n => a n * x ^ n))
    {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (r : ℂ) ε))
    (hg_eq : ∀ z : ℂ, ‖z‖ < r → ‖z - (r : ℂ)‖ < ε →
      g z = ∑' n : ℕ, (a n : ℂ) * z ^ n) :
    ∃ x : ℝ, r < x ∧ Summable (fun n => a n * x ^ n) := by
  classical
  set δ : ℝ := min (r / 2) (ε / 4) with hδ
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / 4 := min_le_right _ _
  set c : ℝ := r - δ with hc
  have hc_pos : 0 < c := by rw [hc]; linarith
  have hc_lt : c < r := by rw [hc]; linarith
  have hδ_half_pos : 0 < δ / 2 := by linarith
  have hs_half : Summable fun n => a n * (c + δ / 2) ^ n :=
    hsum _ (by linarith) (by rw [hc]; linarith)
  let b : ℕ → ℝ := pringsheimCoeff a c
  -- Power series of `f` at `c` with radius at least `δ / 2`
  have hf_ser : HasFPowerSeriesOnBall (fun z : ℂ => ∑' n : ℕ, (a n : ℂ) * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (b k : ℂ))) (c : ℂ)
      (ENNReal.ofReal (δ / 2)) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hδ_half_pos, ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
      have ht' : (t : ℝ) < δ / 2 := by
        have h : ((t : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ht
        rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδ_half_pos] at h
      refine FormalMultilinearSeries.le_radius_of_summable
        (p := FormalMultilinearSeries.ofScalars ℂ (fun k => (b k : ℂ))) (r := t) ?_
      have hs_t : Summable fun n => a n * (c + (t : ℝ)) ^ n :=
        hsum _ (by positivity) (by rw [hc]; linarith)
      have hfam := (summable_pringsheimTerm ha hc_pos.le t.2 hs_t).prod
      refine hfam.congr fun k => ?_
      rw [tsum_pringsheimTerm_col, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (pringsheimCoeff_nonneg ha hc_pos.le k)]
      rfl
    · intro y hy
      have hy' : ‖y‖ < δ / 2 := by
        rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_half_pos,
          dist_zero_right] at hy
        exact hy
      have h := hasSum_recenter ha hc_pos.le hδ_half_pos hs_half hy'.le
      refine h.congr_fun fun k => ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  -- Cauchy power series of `g` at `c` on closed ball of radius `R = 2 * δ`
  have hR_pos : (0 : ℝ) < 2 * δ := by linarith
  let R : ℝ≥0 := Real.toNNReal (2 * δ)
  have hR_coe : (R : ℝ) = 2 * δ := Real.coe_toNNReal _ hR_pos.le
  have hR_pos' : 0 < R := by
    have : (0 : ℝ) < R := by rw [hR_coe]; exact hR_pos
    exact_mod_cast this
  have hcb : Metric.closedBall (c : ℂ) R ⊆ Metric.ball (r : ℂ) ε := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, hR_coe] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z - (r : ℂ)‖ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - (r : ℂ)‖ := by
      have := norm_add_le (z - (c : ℂ)) ((c : ℂ) - (r : ℂ))
      simpa using this
    have h2 : ‖(c : ℂ) - (r : ℂ)‖ = δ := by
      have : (c : ℂ) - (r : ℂ) = ((-δ : ℝ) : ℂ) := by rw [hc]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    linarith
  have hg_ball := (hg_diff.mono hcb).hasFPowerSeriesOnBall hR_pos'
  -- `f` and `g` agree near `c`
  have hev : (fun z : ℂ => ∑' n : ℕ, (a n : ℂ) * z ^ n) =ᶠ[𝓝 (c : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | ‖z‖ < r ∧ ‖z - (r : ℂ)‖ < ε} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
    have hmem : (c : ℂ) ∈ {z : ℂ | ‖z‖ < r ∧ ‖z - (r : ℂ)‖ < ε} := by
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]; exact hc_lt
      · have : (c : ℂ) - (r : ℂ) = ((-δ : ℝ) : ℂ) := by rw [hc]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
        linarith
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (hg_eq z hz.1 hz.2).symm
  have hfp_g : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ (fun k => (b k : ℂ)))
      (c : ℂ) := (hf_ser.hasFPowerSeriesAt).congr hev
  have hseries_eq : cauchyPowerSeries g (c : ℂ) R =
      FormalMultilinearSeries.ofScalars ℂ (fun k => (b k : ℂ)) :=
    hg_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hfp_g
  have hg_ser : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (b k : ℂ))) (c : ℂ) R :=
    hseries_eq ▸ hg_ball
  -- Evaluate the `g`-series at `w = 3 * δ / 2 < 2 * δ`
  set w : ℝ := 3 * δ / 2 with hw
  have hw_pos : 0 < w := by rw [hw]; linarith
  have hw_mem : ((w : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hw_pos.le, ← ENNReal.ofReal_coe_nnreal, hR_coe,
      ENNReal.ofReal_lt_ofReal_iff hR_pos]
    rw [hw]; linarith
  have hgw_c : HasSum (fun k : ℕ => ((b k * w ^ k : ℝ) : ℂ)) (g ((c : ℂ) + (w : ℂ))) := by
    have h1 := hg_ser.hasSum hw_mem
    refine h1.congr_fun fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    push_cast; ring
  have hbw_sum : Summable (fun k : ℕ => b k * w ^ k) :=
    (Complex.reCLM.hasSum hgw_c).summable.congr fun k => Complex.ofReal_re _
  -- Tonelli swap on `(k, n) ↦ pringsheimTerm a c w k n ≥ 0`
  have h2d_sum : Summable (fun p : ℕ × ℕ => pringsheimTerm a c w p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => pringsheimTerm_nonneg ha hc_pos.le hw_pos.le _ _)]
    refine ⟨fun k => ?_, ?_⟩
    · have hcol := (summable_pringsheimRow ha hc_pos.le hδ_half_pos hs_half k).mul_right (w ^ k)
      exact hcol.congr fun n => rfl
    · refine hbw_sum.congr fun k => ?_
      exact (tsum_pringsheimTerm_col a c w k).symm
  have hcw_sum : Summable (fun n : ℕ => a n * (c + w) ^ n) := by
    have htrans := h2d_sum.prod_symm.prod
    refine htrans.congr fun n => ?_
    exact (hasSum_pringsheimTerm_row a c w n).tsum_eq
  exact ⟨c + w, by rw [hc, hw]; linarith, hcw_sum⟩

/-- **Boundary Summability Corollary (`Summable (fun n => a n * r ^ n)`):**
Under the hypotheses of Pringsheim–Vivanti (`exists_summable_gt_of_analytic_extension`),
the nonnegative series converges right at the boundary radius `x = r`. -/
theorem summable_at_radius_of_analytic_extension
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x : ℝ, 0 ≤ x → x < r → Summable (fun n => a n * x ^ n))
    {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (r : ℂ) ε))
    (hg_eq : ∀ z : ℂ, ‖z‖ < r → ‖z - (r : ℂ)‖ < ε →
      g z = ∑' n : ℕ, (a n : ℂ) * z ^ n) :
    Summable (fun n => a n * r ^ n) := by
  obtain ⟨x, hrx, hx_sum⟩ :=
    exists_summable_gt_of_analytic_extension ha hr hsum hε hg_diff hg_eq
  refine hx_sum.of_nonneg_of_le (fun n => by have := ha n; positivity) fun n => ?_
  have := ha n
  gcongr

end GeometricSingularityLoop
