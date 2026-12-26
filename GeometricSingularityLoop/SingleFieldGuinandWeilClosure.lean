module

public import GeometricSingularityLoop.ZetaRectCauchyResidueUnconditional

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Every Zero of `riemannZeta` in `[-1/2, 3/2] × [T, T + 1]` Must Lie in `cert.localZeros T`:**
If `ρ = x + i t` with `x ∈ [-1/2, 3/2]`, `t ∈ [T, T + 1]` (`T ≥ e`), and `riemannZeta ρ = 0`
did NOT belong to `cert.localZeros T`, then approaching `ρ` horizontally from the right
(`s(δ) = ρ + δ`) would force `ζ'/ζ` to blow up like `ord_ρ(ζ) / δ` while the finite sum
over `cert.localZeros T` remains bounded, contradicting `cert.partial_fraction_rem`. -/
theorem mem_localZeros_of_hadamard_cert
    (cert : HadamardLocalPartialFractionCert 1)
    {T t x : ℝ} (hT : Real.exp 1 ≤ T)
    (ht : t ∈ Icc T (T + 1)) (hx : x ∈ Icc (-1 / 2 : ℝ) (3 / 2))
    (hz : riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) = 0) :
    ((x : ℂ) + (t : ℝ) * Complex.I) ∈ cert.localZeros T := by
  by_contra hnot
  set ρ : ℂ := (x : ℂ) + (t : ℝ) * Complex.I
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (le_trans hT ht.1)
  have hρ1 : ρ ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [ρ] at this; linarith
  have hgz : zetaMulSubOne ρ = 0 := by rw [zetaMulSubOne_of_ne_one hρ1, hz, mul_zero]
  have h0 : 0 < x := by
    by_contra hle
    have hre : ρ.re = x := by simp [ρ]
    exact zetaMulSubOne_ne_zero_of_neg_one_lt_re_le_zero
      (by linarith [hx.1]) (by rw [hre]; exact not_lt.mp hle) hgz
  have h1 : x < 1 := by
    by_contra hge
    have hre : ρ.re = x := by simp [ρ]
    exact zetaMulSubOne_ne_zero_of_one_le_re (by rw [hre]; exact not_lt.mp hge) hgz
  have hord : 1 ≤ zetaZeroOrder ρ :=
    zetaZeroOrder_pos_of_zero (by simpa [ρ] using h0) (by simpa [ρ] using h1) hz
  obtain ⟨H, hH_an, hH_ev⟩ := exists_analyticAt_logDeriv_zetaMulSubOne_sub_pole ρ
  let S : ℂ → ℂ := fun s => ∑ ρ' ∈ cert.localZeros T, (s - ρ')⁻¹
  have hS_cont : ContinuousAt S ρ := by
    have hS_an : AnalyticAt ℂ S ρ := by
      refine Finset.analyticAt_fun_sum (cert.localZeros T) fun ρ' hρ' => ?_
      have hne : ρ - ρ' ≠ 0 := sub_ne_zero.mpr fun h => hnot (h ▸ hρ')
      exact (analyticAt_id.sub analyticAt_const).inv hne
    exact hS_an.continuousAt
  let R_loc : ℂ → ℂ := fun s => H s - (s - 1)⁻¹ - S s
  have hR_cont : ContinuousAt R_loc ρ :=
    (hH_an.continuousAt.sub ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hρ1))).sub
      hS_cont
  -- Approach `ρ` along `s(δ) = ρ + δ` for `δ → 0⁺`
  let path : ℝ → ℂ := fun δ => ρ + (δ : ℂ)
  have hpath_tend : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0' : Tendsto (fun δ : ℝ => ρ + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (ρ + (0 : ℂ))) :=
        tendsto_const_nhds.add
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa [path] using h0'
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [mem_compl_iff, mem_singleton_iff, path]
      intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      exact ne_of_gt hδ hre
  have hR_bdd : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ‖R_loc (path δ)‖ ≤ ‖R_loc ρ‖ + 1 := by
    have hball : ∀ᶠ s in 𝓝 ρ, ‖R_loc s - R_loc ρ‖ < 1 := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hR_cont.tendsto) 1 zero_lt_one
    have hcomp := (hpath_tend.mono_right nhdsWithin_le_nhds).eventually hball
    filter_upwards [hcomp] with δ hδ
    have htri : ‖R_loc (path δ)‖ ≤ ‖R_loc (path δ) - R_loc ρ‖ + ‖R_loc ρ‖ := by
      calc ‖R_loc (path δ)‖ = ‖(R_loc (path δ) - R_loc ρ) + R_loc ρ‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hpath_ne1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), path δ ≠ 1 := by
    have hne1_nhds : ∀ᶠ s : ℂ in 𝓝 ρ, s ≠ 1 :=
      (isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hρ1
    exact (hpath_tend.mono_right nhdsWithin_le_nhds).eventually hne1_nhds
  have hpath_ne0 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), zetaMulSubOne (path δ) ≠ 0 :=
    hpath_tend.eventually (zetaMulSubOne_eventually_ne_zero ρ)
  have hpath_H : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      _root_.deriv zetaMulSubOne (path δ) / zetaMulSubOne (path δ) -
        (zetaZeroOrder ρ : ℂ) * (path δ - ρ)⁻¹ = H (path δ) :=
    hpath_tend.eventually hH_ev
  have hpath_small : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 / 4 := by
    have hlt : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 / 4 :=
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with δ hδ0 hδ4
    exact ⟨hδ0, le_of_lt hδ4⟩
  have hinv_bdd :
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        δ⁻¹ ≤ cert.B * Real.log T + (‖R_loc ρ‖ + 1) := by
    filter_upwards [hpath_small, hpath_ne1, hpath_ne0, hpath_H, hR_bdd] with
      δ ⟨hδ0, hδ4⟩ hne1 hne0 hHeq hRle
    have hxd_mem : x + δ ∈ Icc (1 / 2 - (1 : ℝ)) (1 / 2 + (1 : ℝ)) := ⟨by linarith, by linarith⟩
    have hpath_eq : path δ = ((x + δ : ℝ) : ℂ) + (t : ℝ) * Complex.I := by
      dsimp only [path, ρ]; push_cast; ring
    have hpf := cert.partial_fraction_rem T hT t ht (x + δ) hxd_mem
    rw [← hpath_eq] at hpf
    have hzeta_ne : riemannZeta (path δ) ≠ 0 := by
      intro hz0
      apply hne0
      rw [zetaMulSubOne_of_ne_one hne1, hz0, mul_zero]
    have hlog := zetaLogDeriv_add_pole_eq_logDeriv_zetaMulSubOne hne1 hzeta_ne
    have hsub_ρ : path δ - ρ = (δ : ℂ) := by dsimp [path]; ring
    have hdecomp :
        (zetaZeroOrder ρ : ℂ) * (δ : ℂ)⁻¹ =
          (zetaLogDeriv (path δ) - S (path δ)) - R_loc (path δ) := by
      dsimp only [R_loc]
      rw [hsub_ρ] at hHeq
      linear_combination -hHeq - hlog
    have hnorm_lhs : ‖(zetaZeroOrder ρ : ℂ) * (δ : ℂ)⁻¹‖ = (zetaZeroOrder ρ : ℝ) * δ⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le]
    have hge_inv : δ⁻¹ ≤ (zetaZeroOrder ρ : ℝ) * δ⁻¹ := by
      have h1le : (1 : ℝ) ≤ (zetaZeroOrder ρ : ℝ) := by exact_mod_cast hord
      have hinv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ0.le
      nlinarith
    have htri :
        ‖(zetaLogDeriv (path δ) - S (path δ)) - R_loc (path δ)‖ ≤
          ‖zetaLogDeriv (path δ) - S (path δ)‖ + ‖R_loc (path δ)‖ := norm_sub_le _ _
    have hnorm_eq := congrArg norm hdecomp
    rw [hnorm_lhs] at hnorm_eq
    linarith
  have hnot_bdd : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      cert.B * Real.log T + (‖R_loc ρ‖ + 1) < δ⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually
      (eventually_gt_atTop (cert.B * Real.log T + (‖R_loc ρ‖ + 1)))
  have hcontra : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hinv_bdd, hnot_bdd] with δ h1 h2
    linarith
  exact hcontra.exists.elim fun _ h => h

/-- **Combined Zero-Free + `O(log² T)` Horizontal Height Existence From `HadamardLocalPartialFractionCert 1`:** -/
theorem exists_zeroFree_log_sq_height_of_hadamard_cert
    (cert : HadamardLocalPartialFractionCert 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∃ t ∈ Icc T (T + 1),
      (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2), riemannZeta ((x : ℂ) + (t : ℝ) * Complex.I) ≠ 0) ∧
      (∀ x ∈ Icc (-1 / 2 : ℝ) (3 / 2),
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I)‖ ≤
          (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log t ^ 2) := by
  classical
  let Z : Finset ℂ := cert.localZeros T
  let S : Finset ℝ := Z.image Complex.im
  obtain ⟨t, ht_mem, ht_gap⟩ := exists_pigeonhole_gap_in_unit_interval T S
  refine ⟨t, ht_mem, ?_, ?_⟩
  · -- Zero-free on `[-1/2, 3/2] × {t}`
    intro x hx hz0
    have hmem : ((x : ℂ) + (t : ℝ) * Complex.I) ∈ Z :=
      mem_localZeros_of_hadamard_cert cert hT ht_mem hx hz0
    have him_mem : t ∈ S := by
      have : ((x : ℂ) + (t : ℝ) * Complex.I).im = t := by simp
      rw [← this]
      exact Finset.mem_image_of_mem Complex.im hmem
    have hgap := ht_gap t him_mem
    have hpos : (0 : ℝ) < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
    rw [sub_self, abs_zero] at hgap
    linarith
  · -- Horizontal `O(log² t)` bound on `ζ'/ζ`
    have hS_le : (S.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hδ_pos : 0 < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
    have ht_sum : ∀ x : ℝ,
        ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤
          2 * (Z.card : ℝ) * ((Z.card : ℝ) + 1) := fun x => by
      calc ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖
          ≤ ∑ ρ ∈ Z, ‖((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _ρ ∈ Z, (2 * ((S.card : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hgap := ht_gap ρ.im (Finset.mem_image_of_mem Complex.im hρ)
            have hinv := norm_inv_sub_le_of_im_gap (x := x) hδ_pos hgap
            simpa [one_div] using hinv
        _ = (Z.card : ℝ) * (2 * ((S.card : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Z.card : ℝ) * (2 * ((Z.card : ℝ) + 1)) := by gcongr
        _ = 2 * (Z.card : ℝ) * ((Z.card : ℝ) + 1) := by ring
    intro x hx
    have hx' : x ∈ Icc (1 / 2 - (1 : ℝ)) (1 / 2 + (1 : ℝ)) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
    have hlogT_ge1 : 1 ≤ Real.log T := by
      have := Real.log_le_log (Real.exp_pos 1) hT
      rwa [Real.log_exp] at this
    have hlogT_le_logt : Real.log T ≤ Real.log t := Real.log_le_log hT_pos ht_mem.1
    have hlogt_ge1 : 1 ≤ Real.log t := le_trans hlogT_ge1 hlogT_le_logt
    have hcard_le : (Z.card : ℝ) ≤ cert.A * Real.log t :=
      le_trans (cert.card_le T hT) (mul_le_mul_of_nonneg_left hlogT_le_logt cert.hA)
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
    have hrem :
        ‖zetaLogDeriv ((x : ℂ) + (t : ℝ) * Complex.I) -
            ∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤ cert.B * Real.log t :=
      le_trans (cert.partial_fraction_rem T hT t ht_mem x hx')
        (mul_le_mul_of_nonneg_left hlogT_le_logt cert.hB)
    have hsum_le :
        ‖∑ ρ ∈ Z, ((x : ℂ) + (t : ℝ) * Complex.I - ρ)⁻¹‖ ≤
          2 * (cert.A * Real.log t) * (cert.A * Real.log t + 1) := by
      refine le_trans (ht_sum x) ?_
      have hz_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      have hA_nn : 0 ≤ cert.A * Real.log t := mul_nonneg cert.hA (by linarith)
      nlinarith
    have hlog_le_sq : Real.log t ≤ Real.log t ^ 2 := by nlinarith
    have hcoeff : 0 ≤ 2 * cert.A + cert.B := by linarith [cert.hA, cert.hB]
    nlinarith

/-- **Canonical Zero-Free Width-1 Pigeonhole Height Sequence From `HadamardLocalPartialFractionCert 1`:** -/
noncomputable def zeroFreePigeonholeHeight
    (cert : HadamardLocalPartialFractionCert 1) (k : ℕ) : ℝ :=
  Classical.choose <|
    exists_zeroFree_log_sq_height_of_hadamard_cert cert
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))

/-- **Canonical Zero-Free Width-1 `GuinandWeilBox` Sequence From `HadamardLocalPartialFractionCert 1`:** -/
noncomputable def zeroFreePigeonholeBoxSeq
    (cert : HadamardLocalPartialFractionCert 1) (k : ℕ) : GuinandWeilBox where
  σ₀ := 1
  T := zeroFreePigeonholeHeight cert k
  hσ₀ := by norm_num
  hT := lt_of_lt_of_le
    (by linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k])
    (Classical.choose_spec <|
      exists_zeroFree_log_sq_height_of_hadamard_cert cert
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))).1.1

theorem tendsto_zeroFreePigeonholeBoxSeq_T (cert : HadamardLocalPartialFractionCert 1) :
    Tendsto (fun k : ℕ => (zeroFreePigeonholeBoxSeq cert k).T) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (Filter.tendsto_atTop_add_const_left atTop (Real.exp 1)
    tendsto_natCast_atTop_atTop)
  exact (Classical.choose_spec <|
    exists_zeroFree_log_sq_height_of_hadamard_cert cert
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))).1.1

theorem riemannZeta_ne_zero_on_zeroFreePigeonholeBoxSeq_top
    (cert : HadamardLocalPartialFractionCert 1) (k : ℕ)
    {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (3 / 2)) :
    riemannZeta ((x : ℂ) + ((zeroFreePigeonholeBoxSeq cert k).T : ℝ) * Complex.I) ≠ 0 :=
  (Classical.choose_spec <|
    exists_zeroFree_log_sq_height_of_hadamard_cert cert
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))).2.1 x hx

theorem norm_zetaLogDeriv_zeroFreePigeonholeBoxSeq_top_le
    (cert : HadamardLocalPartialFractionCert 1) (k : ℕ)
    {x : ℝ} (hx : x ∈ Icc (zeroFreePigeonholeBoxSeq cert k).leftRe (zeroFreePigeonholeBoxSeq cert k).rightRe) :
    ‖zetaLogDeriv ((x : ℂ) + ((zeroFreePigeonholeBoxSeq cert k).T : ℝ) * Complex.I)‖ ≤
      (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log (zeroFreePigeonholeBoxSeq cert k).T ^ 2 := by
  have hx' : x ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    unfold GuinandWeilBox.leftRe GuinandWeilBox.rightRe zeroFreePigeonholeBoxSeq at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (Classical.choose_spec <|
    exists_zeroFree_log_sq_height_of_hadamard_cert cert
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))).2.2 x hx'

/-- **Exact Multiplicity-Weighted Contour Master Decomposition (Zero Extra Hypotheses!):** -/
theorem finiteZeroSpectralSumWithMult_eq_contour_master_decomposition
    (box : GuinandWeilBox) (hσ : box.σ₀ = 1)
    (hno_top : ∀ x : ℝ, x ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
      riemannZeta ((x : ℂ) + (box.T : ℝ) * Complex.I) ≠ 0)
    (pw : PaleyWienerTestFunction) :
    finiteZeroSpectralSumWithMult pw.f (canonicalBoxEnclosedZeroSet box).zeros =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw) +
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-box.T)..box.T,
            weilZetaContourIntegrand pw.reflect (((1 / 2 + box.σ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      weilPoleContribution pw.f +
      criticalLineArchimedeanGammaIntegral box.T pw -
      shiftHorizontalArchimedeanError box.σ₀ box.T pw := by
  have hrect := guinandWeilRectIntegral_weilZeta_unconditional box hσ hno_top pw
  have hσ_hi : box.σ₀ < 5 / 2 := by rw [hσ]; norm_num
  have hav : avoidsTrivialGammaPoles box.σ₀ := by rw [hσ]; exact avoidsTrivialGammaPoles_one
  have hsplit :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral box (weilZetaContourIntegrand pw) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw) +
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            guinandWeilVerticalIntegral box (weilZetaContourIntegrand pw) := by
    unfold guinandWeilRectIntegral
    ring
  have hvert := normalized_guinandWeilVerticalIntegral_eq_prime_add_archimedean box hav pw
  have hshift := verticalArchimedeanGammaIntegral_contour_shift_to_criticalLine
    box.hσ₀ hσ_hi box.hT pw
  unfold weilPoleContribution
  rw [hsplit, hvert, hshift] at hrect
  linear_combination -hrect

/-- **THE COMPLETE GUINAND–WEIL EXPLICIT FORMULA FROM `HadamardLocalPartialFractionCert 1` ALONE:**
Proves unconditionally that from the SINGLE analytic hypothesis `cert : HadamardLocalPartialFractionCert 1`
(zero other fields, zero extra contour/residue/Archimedean/enclosure assumptions!),
`∑_{ρ ∈ Z(box_k)} ord_ρ(ζ) * f̂((ρ - 1/2)/i) → exactExplicitWeilFunctional pw`
for EVERY `pw : PaleyWienerTestFunction`! -/
theorem tendsto_guinandWeil_explicit_formula_of_hadamard
    (cert : HadamardLocalPartialFractionCert 1) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        finiteZeroSpectralSumWithMult pw.f
          (canonicalBoxEnclosedZeroSet (zeroFreePigeonholeBoxSeq cert k)).zeros)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw)) := by
  let box := zeroFreePigeonholeBoxSeq cert
  have hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀ := fun _ => rfl
  have hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop :=
    tendsto_zeroFreePigeonholeBoxSeq_T cert
  have hC_nn : 0 ≤ 2 * cert.A ^ 2 + 2 * cert.A + cert.B := by
    have := cert.hA; have := cert.hB; positivity
  have hHoriz := tendsto_normalized_horizontal_zero_of_top_bound
    box hσ_const hT_lim hC_nn
    (fun k x hx => norm_zetaLogDeriv_zeroFreePigeonholeBoxSeq_top_le cert k hx) pw
  have hPrime :=
    (tendsto_twoSided_vertical_neg_explicitPrimeOrbitTrace pw (σ₀ := 1) (by norm_num)).comp hT_lim
  have hPole : Tendsto (fun _ : ℕ => weilPoleContribution pw.f) atTop (𝓝 (weilPoleContribution pw.f)) :=
    tendsto_const_nhds
  have hCrit := tendsto_criticalLineArchimedeanGammaIntegral_exact_comp pw hT_lim
  have hShift := tendsto_shiftHorizontalArchimedeanError_zero_comp pw hT_lim
  have hComb := (((hHoriz.add hPrime).add hPole).add hCrit).sub hShift
  have hlim_eq :
      (0 + -explicitPrimeOrbitTrace pw.f + weilPoleContribution pw.f +
        exactArchimedeanDensityIntegral pw.f) - 0 = exactExplicitWeilFunctional pw := by
    unfold exactExplicitWeilFunctional exactExplicitArchimedeanTrace
    ring
  rw [hlim_eq] at hComb
  refine hComb.congr fun k => ?_
  have hdecomp := finiteZeroSpectralSumWithMult_eq_contour_master_decomposition
    (box k) rfl (fun x hx => riemannZeta_ne_zero_on_zeroFreePigeonholeBoxSeq_top cert k hx) pw
  dsimp only [Function.comp_def]
  exact hdecomp.symm

/-- **Real-Part Multiplicity-Weighted Self-Convolution Convergence From `HadamardLocalPartialFractionCert 1`:** -/
theorem tendsto_guinandWeil_selfConvolution_re_of_hadamard
    (cert : HadamardLocalPartialFractionCert 1) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ =>
        (finiteZeroSpectralSumWithMult (weilSelfConvolution pw.f)
          (canonicalBoxEnclosedZeroSet (zeroFreePigeonholeBoxSeq cert k)).zeros).re)
      atTop
      (𝓝 (exactExplicitWeilFunctional pw.selfConvolveUnconditional).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_guinandWeil_explicit_formula_of_hadamard cert pw.selfConvolveUnconditional)

/-- **Single-Condition Multiplicity-Weighted Off-Line Residual Bound:** -/
def HadamardOffLineResidualBound (cert : HadamardLocalPartialFractionCert 1) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re ≠ 1 / 2 →
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∀ᶠ k : ℕ in atTop,
        ∑ ρ' ∈ (canonicalBoxEnclosedZeroSet (zeroFreePigeonholeBoxSeq cert k)).zeros.erase ρ,
          (zetaZeroOrder ρ' : ℝ) *
            (loopMellinFourierTransform
              (weilSelfConvolution (canonicalOffLineInterferometer ρ a).f)
              (criticalStripToSpectral ρ')).re ≤ C

/-- **ULTIMATE 1-FIELD EXPLICIT-FORMULA CLOSURE OF `_root_.RiemannHypothesis` (Modules 96–133):**
Derives Mathlib's canonical `_root_.RiemannHypothesis` from ONLY:
1. `cert : HadamardLocalPartialFractionCert 1` (the SOLE remaining explicit-formula analytic input —
   with Cauchy residue `h_rect_residue`, zero finiteness `zeroSet`, eventual enclosure, exact
   Archimedean evaluation `h_crit_arch`, horizontal shift decay `h_shift_horiz_zero`, two-sided
   prime-orbit trace, Schwarz reflection, and pole extraction ALL 100% UNCONDITIONALLY PROVED!),
2. `hWeilPos : ExactPaleyWienerWeilPositivity`,
3. `hRes : HadamardOffLineResidualBound cert`. -/
theorem riemannHypothesis_of_hadamardCert
    (cert : HadamardLocalPartialFractionCert 1)
    (hWeilPos : ExactPaleyWienerWeilPositivity)
    (hRes : HadamardOffLineResidualBound cert) :
    _root_.RiemannHypothesis := by
  refine gsl_canonical_riemann_hypothesis ⟨?_⟩
  intro ρ h0 h1 hz
  by_contra hoff
  let pw0 :=
    (PaleyWienerTestFunction.ofBump (1 / 2) 1 (by norm_num) (by norm_num)).modulate (-ρ.im)
  let β : ℝ := 1 / 2 - ρ.re
  have hβ : β ≠ 0 := by intro h0'; dsimp only [β] at h0'; apply hoff; linarith
  have hpos := modulatedBump_selfConvolution_offline_pos ρ.im β (1 / 2) 1 (by norm_num) (by norm_num)
  let c₀ : ℝ :=
    (loopMellinFourierTransform (weilSelfConvolution pw0.f)
      ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re
  have hc₀ : 0 < c₀ := hpos.1
  have hpw0_r :
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I) = (c₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hpos.2
  obtain ⟨C, hC⟩ := hRes ρ h0 h1 hz hoff
  obtain ⟨a, ha_pos, ha⟩ := exists_shift_sinh_sq_gt hβ ((|C| + 1) / c₀ + 1)
  let g : PaleyWienerTestFunction := canonicalOffLineInterferometer ρ a
  have hg_at_rho :
      (loopMellinFourierTransform (weilSelfConvolution g.f)
        (criticalStripToSpectral ρ)).re =
      -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    change (loopMellinFourierTransform (weilSelfConvolution (pw0.antiShiftPair a ρ.im).f)
      (criticalStripToSpectral ρ)).re = _
    rw [criticalStripToSpectral_eq_re_im,
        loopMellinFourierTransform_antiShiftPair_selfConvolution,
        antiShiftFactor_offline]
    change (((-(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 : ℝ) : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw0.f)
        ((ρ.im : ℂ) + (β : ℂ) * Complex.I)).re = _
    rw [hpw0_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hord : (1 : ℝ) ≤ (zetaZeroOrder ρ : ℝ) := by
    exact_mod_cast zetaZeroOrder_pos_of_zero h0 h1 hz
  have hterm_le :
      (zetaZeroOrder ρ : ℝ) *
          (loopMellinFourierTransform (weilSelfConvolution g.f)
            (criticalStripToSpectral ρ)).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
    rw [hg_at_rho]
    have hsq_nn : 0 ≤ (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ := by
      exact mul_nonneg (sq_nonneg _) hc₀.le
    nlinarith
  have hlim_g := tendsto_guinandWeil_selfConvolution_re_of_hadamard cert g
  have hencl := eventually_mem_canonicalBoxEnclosedZeroSet
    (zeroFreePigeonholeBoxSeq cert) (tendsto_zeroFreePigeonholeBoxSeq_T cert) h0 h1 hz
  have hineq_ev :
      ∀ᶠ k : ℕ in atTop,
        (finiteZeroSpectralSumWithMult (weilSelfConvolution g.f)
          (canonicalBoxEnclosedZeroSet (zeroFreePigeonholeBoxSeq cert k)).zeros).re ≤
          -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C := by
    filter_upwards [hencl, hC a ha_pos] with k hk_mem hk_res
    unfold finiteZeroSpectralSumWithMult
    rw [Complex.re_sum]
    have hre_term :
        ∀ ρ' : ℂ,
          ((zetaZeroOrder ρ' : ℂ) *
            loopMellinFourierTransform (weilSelfConvolution g.f)
              (criticalStripToSpectral ρ')).re =
          (zetaZeroOrder ρ' : ℝ) *
            (loopMellinFourierTransform (weilSelfConvolution g.f)
              (criticalStripToSpectral ρ')).re := fun ρ' => by
      rw [show (zetaZeroOrder ρ' : ℂ) = ((zetaZeroOrder ρ' : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hre_term]
    have hsplit := Finset.add_sum_erase
      (canonicalBoxEnclosedZeroSet (zeroFreePigeonholeBoxSeq cert k)).zeros
      (fun ρ' => (zetaZeroOrder ρ' : ℝ) *
        (loopMellinFourierTransform (weilSelfConvolution g.f)
          (criticalStripToSpectral ρ')).re) hk_mem
    rw [← hsplit]
    linarith
  have hW_le :
      (exactExplicitWeilFunctional g.selfConvolveUnconditional).re ≤
        -(Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ + C :=
    le_of_tendsto hlim_g hineq_ev
  have hmul : ((|C| + 1) / c₀ + 1) * c₀ <
      (Real.exp (β * a) - Real.exp (-(β * a))) ^ 2 * c₀ :=
    mul_lt_mul_of_pos_right ha hc₀
  have hcancel : ((|C| + 1) / c₀ + 1) * c₀ = |C| + 1 + c₀ := by
    field_simp [ne_of_gt hc₀]
  have hW_neg : (exactExplicitWeilFunctional g.selfConvolveUnconditional).re < 0 := by
    have hC_le : C ≤ |C| := le_abs_self C
    linarith
  have hW_nonneg : 0 ≤ (exactExplicitWeilFunctional g.selfConvolveUnconditional).re := hWeilPos g
  linarith

end GeometricSingularityLoop
