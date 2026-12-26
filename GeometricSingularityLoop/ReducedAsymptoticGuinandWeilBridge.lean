module

public import GeometricSingularityLoop.ArchimedeanHorizontalDecayBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators

/-- **Canonical Pigeonhole Height Selector at Width `σ₀ = 1`:**
Given `cert : HadamardLocalPartialFractionCert 1`, chooses for each `k : ℕ` a height
`T_k ∈ [e + k, e + k + 1]` satisfying the unconditional `O((log T_k)²)` horizontal
bound on `ζ'/ζ` across `[-1/2, 3/2]`. -/
noncomputable def pigeonholeHeightAtOne (cert : HadamardLocalPartialFractionCert 1) (k : ℕ) : ℝ :=
  Classical.choose <|
    exists_horizontal_log_sq_bound_of_hadamard_partial_fraction
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))
      cert.hA cert.hB
      (cert.localZeros (Real.exp 1 + (k : ℝ)))
      (cert.card_le _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (cert.partial_fraction_rem _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- **Interval Membership of `pigeonholeHeightAtOne cert k` in `[e + k, e + k + 1]`:** -/
theorem pigeonholeHeightAtOne_mem (cert : HadamardLocalPartialFractionCert 1) (k : ℕ) :
    pigeonholeHeightAtOne cert k ∈ Icc (Real.exp 1 + (k : ℝ)) (Real.exp 1 + (k : ℝ) + 1) :=
  (Classical.choose_spec <|
    exists_horizontal_log_sq_bound_of_hadamard_partial_fraction
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))
      cert.hA cert.hB
      (cert.localZeros (Real.exp 1 + (k : ℝ)))
      (cert.card_le _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (cert.partial_fraction_rem _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).1

/-- **Top Horizontal `O((log T_k)²)` Bound on `ζ'/ζ` Along `pigeonholeHeightAtOne cert k`:** -/
theorem norm_zetaLogDeriv_pigeonholeHeightAtOne_le
    (cert : HadamardLocalPartialFractionCert 1) (k : ℕ)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 - (1 : ℝ)) (1 / 2 + (1 : ℝ))) :
    ‖zetaLogDeriv ((x : ℂ) + (pigeonholeHeightAtOne cert k : ℝ) * Complex.I)‖ ≤
      (2 * cert.A ^ 2 + 2 * cert.A + cert.B) * Real.log (pigeonholeHeightAtOne cert k) ^ 2 :=
  (Classical.choose_spec <|
    exists_horizontal_log_sq_bound_of_hadamard_partial_fraction
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))
      cert.hA cert.hB
      (cert.localZeros (Real.exp 1 + (k : ℝ)))
      (cert.card_le _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (cert.partial_fraction_rem _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).2 x hx

/-- **Canonical Width-1 Guinand–Weil Box Sequence From `HadamardLocalPartialFractionCert 1`:**
Automatically has `(pigeonholeBoxSeq cert k).σ₀ = 1` definitionally, `(pigeonholeBoxSeq cert k).T → ∞`,
and `O(log² T)` top/bottom horizontal bounds on `ζ'/ζ`. -/
noncomputable def pigeonholeBoxSeq (cert : HadamardLocalPartialFractionCert 1) (k : ℕ) :
    GuinandWeilBox where
  σ₀ := 1
  T := pigeonholeHeightAtOne cert k
  hσ₀ := by norm_num
  hT := lt_of_lt_of_le
    (by linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k])
    (pigeonholeHeightAtOne_mem cert k).1

/-- **Divergence of Canonical Pigeonhole Box Heights (`(pigeonholeBoxSeq cert k).T → +∞`):** -/
theorem tendsto_pigeonholeBoxSeq_T (cert : HadamardLocalPartialFractionCert 1) :
    Tendsto (fun k : ℕ => (pigeonholeBoxSeq cert k).T) atTop atTop := by
  refine tendsto_atTop_mono (fun k => (pigeonholeHeightAtOne_mem cert k).1) ?_
  exact Filter.tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_natCast_atTop_atTop

/-- **Reduced Asymptotic Guinand–Weil Bridge (Modules 112–127):**
Permanently discharges `box`, `hσ_one`, `hT_lim`, `C_zeta`, `hC_nonneg`, `hzeta_top`, `hzeta_bot`,
and `h_shift_horiz_zero` via Modules 112, 116, 125, and 126. Only four analytic fields remain:
1. `hadamard : HadamardLocalPartialFractionCert 1`,
2. `zeroSet : ∀ k, BoxEnclosedZeroSet (pigeonholeBoxSeq hadamard k)`,
3. `h_rect_residue` (Cauchy simple-pole residue identity on each canonical box),
4. `h_crit_arch` (critical-line digamma integral convergence to `archimedeanDensityIntegral`). -/
structure ReducedAsymptoticGuinandWeilBridge where
  hadamard : HadamardLocalPartialFractionCert 1
  zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (pigeonholeBoxSeq hadamard k)
  h_rect_residue :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral (pigeonholeBoxSeq hadamard k) (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f (zeroSet k).zeros -
          loopMellinFourierTransform pw.f (-Complex.I / 2)
  h_crit_arch :
    ∀ pw : PaleyWienerTestFunction,
      Tendsto (fun k : ℕ => criticalLineArchimedeanGammaIntegral (pigeonholeBoxSeq hadamard k).T pw)
        atTop (𝓝 (archimedeanDensityIntegral pw.f))

/-- **Canonical Promotion `ReducedAsymptoticGuinandWeilBridge → AsymptoticGuinandWeilBridge`:** -/
noncomputable def ReducedAsymptoticGuinandWeilBridge.toAsymptoticGuinandWeilBridge
    (r : ReducedAsymptoticGuinandWeilBridge) : AsymptoticGuinandWeilBridge where
  box := pigeonholeBoxSeq r.hadamard
  hσ_one := fun _ => rfl
  hT_lim := tendsto_pigeonholeBoxSeq_T r.hadamard
  C_zeta := 2 * r.hadamard.A ^ 2 + 2 * r.hadamard.A + r.hadamard.B
  hC_nonneg := by
    have := r.hadamard.hA
    have := r.hadamard.hB
    positivity
  hzeta_top := fun k x hx => norm_zetaLogDeriv_pigeonholeHeightAtOne_le r.hadamard k hx
  zeroSet := r.zeroSet
  h_rect_residue := r.h_rect_residue
  h_shift_horiz_zero := fun pw =>
    tendsto_shiftHorizontalArchimedeanError_zero_comp pw (tendsto_pigeonholeBoxSeq_T r.hadamard)
  h_crit_arch := r.h_crit_arch

/-- **Master Explicit Formula Convergence Directly From `ReducedAsymptoticGuinandWeilBridge`:** -/
theorem ReducedAsymptoticGuinandWeilBridge.tendsto_explicit_formula
    (r : ReducedAsymptoticGuinandWeilBridge) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum pw.f (r.zeroSet k).zeros)
      atTop
      (𝓝 (explicitWeilFunctional pw)) :=
  r.toAsymptoticGuinandWeilBridge.tendsto_explicit_formula pw

/-- **Top-Level `_root_.RiemannHypothesis` Closure From `ReducedAsymptoticGuinandWeilBridge`:**
Derives Mathlib's canonical `_root_.RiemannHypothesis` from the 4-field reduced bridge
together with `PaleyWienerWeilPositivity` and `AsymptoticOffLineDomination`. -/
theorem riemannHypothesis_of_reducedAsymptoticGuinandWeilBridge
    (r : ReducedAsymptoticGuinandWeilBridge)
    (hWeilPos : PaleyWienerWeilPositivity)
    (hDom : AsymptoticOffLineDomination r.toAsymptoticGuinandWeilBridge) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_asymptoticGuinandWeilBridge r.toAsymptoticGuinandWeilBridge hWeilPos hDom

end GeometricSingularityLoop
