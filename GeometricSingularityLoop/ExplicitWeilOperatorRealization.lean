module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import GeometricSingularityLoop.LiCriterionUnconditionalEquivalence

@[expose] public section

namespace GeometricSingularityLoop

open Complex MeasureTheory Set Filter Topology BigOperators
open scoped NNReal ENNReal lp

/-- **Hilbert-Space Gram Realization of `exactExplicitWeilFunctional` (Hilbert–Pólya / Connes `L²` Form):**
A complex inner-product space `H` together with a test-function map `psi : PaleyWienerTestFunction → H`
representing the exact Guinand–Weil quadratic form `W_exact(f * f̃) = ⟪psi f, psi f⟫_ℂ`. -/
structure HilbertSpaceWeilGramRealization : Type 1 where
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℂ H]
  psi : PaleyWienerTestFunction → H
  gram_identity :
    ∀ pw : PaleyWienerTestFunction,
      exactExplicitWeilFunctional pw.selfConvolveUnconditional =
        @inner ℂ H instInner.toInner (psi pw) (psi pw)

/-- **Unconditional Deduction of `ExactPaleyWienerWeilPositivity` from Any `HilbertSpaceWeilGramRealization`:** -/
theorem HilbertSpaceWeilGramRealization.toExactPaleyWienerWeilPositivity
    (g : HilbertSpaceWeilGramRealization) : ExactPaleyWienerWeilPositivity := by
  let _ := g.instNormed
  let _ := g.instInner
  intro pw
  rw [g.gram_identity pw]
  have hnorm : @inner ℂ g.H g.instInner.toInner (g.psi pw) (g.psi pw) =
      ((‖g.psi pw‖ : ℂ) ^ 2) :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g.psi pw)
  rw [hnorm, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- **37th Exported `_root_.RiemannHypothesis` Closure Theorem:**
Any Hilbert-space Gram realization `W_exact(f * f̃) = ⟪Ψ(f), Ψ(f)⟫_ℂ` implies `_root_.RiemannHypothesis`
with ZERO extra contour, determinant, or zero-isolation hypotheses! -/
theorem riemannHypothesis_of_hilbertSpaceWeilGramRealization
    (g : HilbertSpaceWeilGramRealization) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_exactPaleyWienerWeilPositivity g.toExactPaleyWienerWeilPositivity

/-- **Canonical `ℓ²(CriticalStripZero)` Wavefunction Associated to a `PaleyWienerTestFunction`:**
`(Ψ_pw)_ρ := √(ord_ρ(ζ)) * f̂(Im(ρ))`. -/
noncomputable def criticalLineL2Wavefun
    (pw : PaleyWienerTestFunction) (ρ : CriticalStripZero) : ℂ :=
  ((Real.sqrt (zetaZeroOrder ρ.val : ℝ)) : ℂ) *
    loopMellinFourierTransform pw.f (ρ.val.im : ℂ)

/-- **Unconditional `Memℓp _ 2` Membership of `criticalLineL2Wavefun pw`:** -/
theorem memℓp_criticalLineL2Wavefun (pw : PaleyWienerTestFunction) :
    Memℓp (criticalLineL2Wavefun pw) 2 := by
  obtain ⟨C, hC_nn, hC⟩ := pw.exists_criticalStrip_inv_sq_bound
  refine memℓp_gen ?_
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hp]
  refine (summable_criticalStripZero_inv_one_add_sq.mul_left (C ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) (fun ρ => ?_)
  dsimp only [criticalLineL2Wavefun]
  rw [Real.rpow_two, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  let s_line : ℂ := (1 / 2 : ℂ) + (ρ.val.im : ℂ) * Complex.I
  have hs0 : 0 < s_line.re := by dsimp [s_line]; norm_num
  have hs1 : s_line.re < 1 := by dsimp [s_line]; norm_num
  have hspec_line : criticalStripToSpectral s_line = (ρ.val.im : ℂ) := by
    unfold criticalStripToSpectral
    apply Complex.ext <;> simp [s_line]
  have hs_im : s_line.im = ρ.val.im := by dsimp [s_line]; simp
  have htr_le : ‖loopMellinFourierTransform pw.f (ρ.val.im : ℂ)‖ ≤
      C * (1 + |ρ.val.im|)⁻¹ ^ 2 := by
    have h := hC s_line hs0 hs1
    rwa [hspec_line, hs_im] at h
  have hsq_le : ‖loopMellinFourierTransform pw.f (ρ.val.im : ℂ)‖ ^ 2 ≤
      C ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2 := by
    have h1 : (1 + |ρ.val.im|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg ρ.val.im])
    have h2 : (1 + |ρ.val.im|)⁻¹ ^ 2 ≤ 1 := by nlinarith [show 0 ≤ (1 + |ρ.val.im|)⁻¹ by positivity]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) htr_le 2
    calc ‖loopMellinFourierTransform pw.f (ρ.val.im : ℂ)‖ ^ 2
        ≤ (C * (1 + |ρ.val.im|)⁻¹ ^ 2) ^ 2 := h3
      _ = C ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2 := by ring
      _ ≤ C ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2 := mul_one _
  calc (zetaZeroOrder ρ.val : ℝ) * ‖loopMellinFourierTransform pw.f (ρ.val.im : ℂ)‖ ^ 2
      ≤ (zetaZeroOrder ρ.val : ℝ) * (C ^ 2 * (1 + |ρ.val.im|)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
    _ = C ^ 2 * ((zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) := by ring

/-- **Explicit Construction of an `ℓ²(CriticalStripZero)` Hilbert-Space Gram Realization from `_root_.RiemannHypothesis`:** -/
noncomputable def hilbertSpaceWeilGramRealization_of_riemannHypothesis
    (hRH : _root_.RiemannHypothesis) : HilbertSpaceWeilGramRealization where
  H := lp (fun _ : CriticalStripZero => ℂ) 2
  psi pw := ⟨criticalLineL2Wavefun pw, memℓp_criticalLineL2Wavefun pw⟩
  gram_identity pw := by
    rw [← exactExplicitWeilFunctional_eq_tsum_criticalStripZeros pw.selfConvolveUnconditional]
    change (∑' ρ : CriticalStripZero,
        (zetaZeroOrder ρ.val : ℂ) *
          loopMellinFourierTransform pw.selfConvolveUnconditional.f
            (criticalStripToSpectral ρ.val)) =
      ∑' ρ : CriticalStripZero,
        inner ℂ (criticalLineL2Wavefun pw ρ) (criticalLineL2Wavefun pw ρ)
    refine tsum_congr fun ρ => ?_
    have hhalf : ρ.val.re = 1 / 2 :=
      critical_strip_re_eq_half_of_RH hRH ρ.property.1 ρ.property.2.1 ρ.property.2.2
    have hself := loopMellinFourierTransform_selfConvolution_of_re_eq_half pw hhalf
    change (zetaZeroOrder ρ.val : ℂ) *
        loopMellinFourierTransform (weilSelfConvolution pw.f) (criticalStripToSpectral ρ.val) = _
    rw [hself, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    dsimp only [criticalLineL2Wavefun]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.normSq_eq_norm_sq]
    norm_cast
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl

/-- **Unconditional Equivalence: `_root_.RiemannHypothesis ↔ Nonempty HilbertSpaceWeilGramRealization`:** -/
theorem riemannHypothesis_iff_nonempty_hilbertSpaceWeilGramRealization :
    _root_.RiemannHypothesis ↔ Nonempty HilbertSpaceWeilGramRealization :=
  ⟨fun hRH => ⟨hilbertSpaceWeilGramRealization_of_riemannHypothesis hRH⟩,
   fun ⟨g⟩ => riemannHypothesis_of_hilbertSpaceWeilGramRealization g⟩

/-- **1-Equation Discrete Real-Spectrum Hilbert–Pólya Trace Realization:**
Replaces the 8-field `SquareSummableWeilMasterRealization` with ONLY a real spectrum `spectrum : ℕ → ℝ`,
nonnegative weights `multiplicity : ℕ → ℝ` satisfying `∑' n, m_n / (1 + |γ_n|)² < ∞`, and the single
exact Guinand–Weil trace identity `∑' n, m_n * f̂(γ_n) = exactExplicitWeilFunctional f`. -/
structure DiscreteRealSpectrumWeilRealization where
  spectrum : ℕ → ℝ
  multiplicity : ℕ → ℝ
  multiplicity_nonneg : ∀ n : ℕ, 0 ≤ multiplicity n
  quad_summable : Summable (fun n : ℕ => multiplicity n * (1 + |spectrum n|)⁻¹ ^ 2)
  trace_eq_exactWeil :
    ∀ pw : PaleyWienerTestFunction,
      (∑' n : ℕ, (multiplicity n : ℂ) *
        loopMellinFourierTransform pw.f (spectrum n : ℂ)) =
      exactExplicitWeilFunctional pw

/-- **Automatic Absolute Summability of the Discrete Real-Spectrum Trace for Every `PaleyWienerTestFunction`:** -/
theorem DiscreteRealSpectrumWeilRealization.summable_trace
    (d : DiscreteRealSpectrumWeilRealization) (pw : PaleyWienerTestFunction) :
    Summable (fun n : ℕ => (d.multiplicity n : ℂ) *
      loopMellinFourierTransform pw.f (d.spectrum n : ℂ)) := by
  obtain ⟨C, _, hC⟩ := pw.exists_criticalStrip_inv_sq_bound
  refine Summable.of_norm_bounded (d.quad_summable.mul_left C) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.multiplicity_nonneg n)]
  let s_n : ℂ := (1 / 2 : ℂ) + (d.spectrum n : ℂ) * Complex.I
  have hs0 : 0 < s_n.re := by dsimp [s_n]; norm_num
  have hs1 : s_n.re < 1 := by dsimp [s_n]; norm_num
  have hspec : criticalStripToSpectral s_n = (d.spectrum n : ℂ) := by
    unfold criticalStripToSpectral
    apply Complex.ext <;> simp [s_n]
  have hsim : s_n.im = d.spectrum n := by dsimp [s_n]; simp
  have hle : ‖loopMellinFourierTransform pw.f (d.spectrum n : ℂ)‖ ≤
      C * (1 + |d.spectrum n|)⁻¹ ^ 2 := by
    have h := hC s_n hs0 hs1
    rwa [hspec, hsim] at h
  calc d.multiplicity n * ‖loopMellinFourierTransform pw.f (d.spectrum n : ℂ)‖
      ≤ d.multiplicity n * (C * (1 + |d.spectrum n|)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (d.multiplicity_nonneg n)
    _ = C * (d.multiplicity n * (1 + |d.spectrum n|)⁻¹ ^ 2) := by ring

/-- **Unconditional Deduction of `ExactPaleyWienerWeilPositivity` from `DiscreteRealSpectrumWeilRealization`:** -/
theorem DiscreteRealSpectrumWeilRealization.toExactPaleyWienerWeilPositivity
    (d : DiscreteRealSpectrumWeilRealization) : ExactPaleyWienerWeilPositivity := by
  intro pw
  rw [← d.trace_eq_exactWeil pw.selfConvolveUnconditional,
      Complex.re_tsum (d.summable_trace pw.selfConvolveUnconditional)]
  refine tsum_nonneg fun n => ?_
  change 0 ≤ ((d.multiplicity n : ℂ) *
      loopMellinFourierTransform (weilSelfConvolution pw.f) (d.spectrum n : ℂ)).re
  rw [pw.selfConvolution_transform_real_eq_normSq (d.spectrum n),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (d.multiplicity_nonneg n) (Complex.normSq_nonneg _)

/-- **38th Exported `_root_.RiemannHypothesis` Closure Theorem:**
Any 1-equation discrete real-spectrum trace realization implies `_root_.RiemannHypothesis`! -/
theorem riemannHypothesis_of_discreteRealSpectrumWeilRealization
    (d : DiscreteRealSpectrumWeilRealization) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_exactPaleyWienerWeilPositivity d.toExactPaleyWienerWeilPositivity

/-- **Explicit Construction of a `DiscreteRealSpectrumWeilRealization` from `_root_.RiemannHypothesis`:** -/
noncomputable def discreteRealSpectrumWeilRealization_of_riemannHypothesis
    (hRH : _root_.RiemannHypothesis) : DiscreteRealSpectrumWeilRealization := by
  classical
  haveI : Countable CriticalStripZero := countable_criticalStripZero
  let enc : CriticalStripZero → ℕ :=
    Classical.choose (Countable.exists_injective_nat CriticalStripZero)
  have henc : Function.Injective enc :=
    Classical.choose_spec (Countable.exists_injective_nat CriticalStripZero)
  let spec : ℕ → ℝ := Function.extend enc (fun ρ : CriticalStripZero => ρ.val.im) 0
  let mult : ℕ → ℝ := Function.extend enc (fun ρ : CriticalStripZero => (zetaZeroOrder ρ.val : ℝ)) 0
  have hmult_nn : ∀ n : ℕ, 0 ≤ mult n := by
    intro n
    by_cases hn : ∃ ρ : CriticalStripZero, enc ρ = n
    · rcases hn with ⟨ρ, rfl⟩
      dsimp only [mult]
      rw [henc.extend_apply]
      exact Nat.cast_nonneg _
    · dsimp only [mult]
      rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply]
  have hquad_eq :
      (fun n : ℕ => mult n * (1 + |spec n|)⁻¹ ^ 2) =
        Function.extend enc
          (fun ρ : CriticalStripZero => (zetaZeroOrder ρ.val : ℝ) * (1 + |ρ.val.im|)⁻¹ ^ 2) 0 := by
    ext n
    by_cases hn : ∃ ρ : CriticalStripZero, enc ρ = n
    · rcases hn with ⟨ρ, rfl⟩
      dsimp only [mult, spec]
      rw [henc.extend_apply, henc.extend_apply, henc.extend_apply]
    · dsimp only [mult]
      rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn,
          Pi.zero_apply, zero_mul]
  have hquad_sum : Summable (fun n : ℕ => mult n * (1 + |spec n|)⁻¹ ^ 2) := by
    rw [hquad_eq, summable_extend_zero henc]
    exact summable_criticalStripZero_inv_one_add_sq
  refine
    { spectrum := spec
      multiplicity := mult
      multiplicity_nonneg := hmult_nn
      quad_summable := hquad_sum
      trace_eq_exactWeil := fun pw => ?_ }
  have htrace_ext :
      (fun n : ℕ => (mult n : ℂ) * loopMellinFourierTransform pw.f (spec n : ℂ)) =
        Function.extend enc
          (fun ρ : CriticalStripZero =>
            (zetaZeroOrder ρ.val : ℂ) *
              loopMellinFourierTransform pw.f (criticalStripToSpectral ρ.val)) 0 := by
    ext n
    by_cases hn : ∃ ρ : CriticalStripZero, enc ρ = n
    · rcases hn with ⟨ρ, rfl⟩
      dsimp only [mult, spec]
      rw [henc.extend_apply, henc.extend_apply, henc.extend_apply]
      have hhalf : ρ.val.re = 1 / 2 :=
        critical_strip_re_eq_half_of_RH hRH ρ.property.1 ρ.property.2.1 ρ.property.2.2
      have hspec_ρ : criticalStripToSpectral ρ.val = (ρ.val.im : ℂ) := by
        apply Complex.ext
        · exact criticalStripToSpectral_re ρ.val
        · exact (re_eq_half_iff_spectral_im_eq_zero ρ.val).mp hhalf
      rw [hspec_ρ, Complex.ofReal_natCast]
    · dsimp only [mult]
      rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn,
          Pi.zero_apply, Complex.ofReal_zero, zero_mul]
      rfl
  rw [htrace_ext, tsum_extend_zero henc,
      exactExplicitWeilFunctional_eq_tsum_criticalStripZeros pw]

/-- **Unconditional Equivalence: `_root_.RiemannHypothesis ↔ Nonempty DiscreteRealSpectrumWeilRealization`:** -/
theorem riemannHypothesis_iff_nonempty_discreteRealSpectrumWeilRealization :
    _root_.RiemannHypothesis ↔ Nonempty DiscreteRealSpectrumWeilRealization :=
  ⟨fun hRH => ⟨discreteRealSpectrumWeilRealization_of_riemannHypothesis hRH⟩,
   fun ⟨d⟩ => riemannHypothesis_of_discreteRealSpectrumWeilRealization d⟩

/-- **Unconditional Equivalence with Canonical `HilbertPolyaBridgeHypotheses`:** -/
theorem riemannHypothesis_iff_nonempty_hilbertPolyaBridgeHypotheses :
    _root_.RiemannHypothesis ↔ Nonempty HilbertPolyaBridgeHypotheses :=
  ⟨fun hRH => ⟨⟨fun _ h0 h1 hz => critical_strip_re_eq_half_of_RH hRH h0 h1 hz⟩⟩,
   fun ⟨h⟩ => gsl_canonical_riemann_hypothesis h⟩

/-- **SIX-WAY 100% UNCONDITIONAL GRAND EQUIVALENCE THEOREM IN LEAN 4:**
Unconditionally unifies:
1. `_root_.RiemannHypothesis` (Mathlib canonical Riemann Hypothesis)
2. `ExactPaleyWienerWeilPositivity` (Weil 1952 distributional positivity criterion)
3. `∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n` (Li 1997 / Bombieri–Lagarias 1999 positivity criterion)
4. `Nonempty HilbertSpaceWeilGramRealization` (Hilbert–Pólya / Connes `L²` Gram inner-product criterion)
5. `Nonempty DiscreteRealSpectrumWeilRealization` (1-equation discrete real-spectrum trace formula)
6. `Nonempty HilbertPolyaBridgeHypotheses` (GTOM critical-line spectral bridge). -/
theorem riemannHypothesis_six_way_unconditional_equivalence :
    (_root_.RiemannHypothesis ↔ ExactPaleyWienerWeilPositivity) ∧
    (_root_.RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ exactLiCoeff n) ∧
    (_root_.RiemannHypothesis ↔ Nonempty HilbertSpaceWeilGramRealization) ∧
    (_root_.RiemannHypothesis ↔ Nonempty DiscreteRealSpectrumWeilRealization) ∧
    (_root_.RiemannHypothesis ↔ Nonempty HilbertPolyaBridgeHypotheses) :=
  ⟨riemannHypothesis_iff_exactPaleyWienerWeilPositivity,
   riemannHypothesis_iff_exactLiCoeff_nonneg,
   riemannHypothesis_iff_nonempty_hilbertSpaceWeilGramRealization,
   riemannHypothesis_iff_nonempty_discreteRealSpectrumWeilRealization,
   riemannHypothesis_iff_nonempty_hilbertPolyaBridgeHypotheses⟩

end GeometricSingularityLoop
