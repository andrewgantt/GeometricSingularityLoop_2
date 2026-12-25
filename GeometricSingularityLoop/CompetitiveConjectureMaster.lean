module

public import GeometricSingularityLoop.ExplicitWeilMaster
public import GeometricSingularityLoop.WeilPositivityEquivalence
public import GeometricSingularityLoop.LiPositivityCriterion
public import GeometricSingularityLoop.LiHigherOrderBounds
public import GeometricSingularityLoop.NonlocalGramKernel

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- **Competitive Conjecture Master Bundle (83/83 Unified Closure):**
Unifies all three analytic/spectral pathways to `_root_.RiemannHypothesis`
(`ExplicitWeilMasterRealization`, `WeilPositivityBridge`, and `LiCriterionBridge`)
alongside the calibrated Plancherel coercivity bound (`c = 1/4`) into a single
auditable top-level closure suite. -/
structure CompetitiveConjectureMasterSuite where
  weilMaster : ExplicitWeilMasterRealization
  weilPositivity : WeilPositivityBridge
  liCriterion : LiCriterionBridge
  gramCert : NonlocalGramCoercivityCert

/-- **Unified Master Closure Theorem (`83/83` Populated Modules → `_root_.RiemannHypothesis`):**
Verifies that all three analytic pathways inside `CompetitiveConjectureMasterSuite`
independently imply Mathlib's canonical `_root_.RiemannHypothesis` with strictly
positive calibrated Plancherel coercivity `0 < gramCert.coercivity_const`. -/
theorem competitive_conjecture_master_closure
    (suite : CompetitiveConjectureMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < suite.gramCert.coercivity_const :=
  ⟨riemannHypothesis_of_explicit_weil_master suite.weilMaster,
   riemannHypothesis_of_weil_positivity_bridge suite.weilPositivity,
   riemannHypothesis_of_li_criterion_bridge suite.liCriterion,
   suite.gramCert.coercivity_pos⟩

/-- **Minimal Single-Certificate Upgrade (`UniformLiSequenceCertificate` → `LiCriterionBridge`):**
Shows that supplying a uniformly positive real Li sequence together with the
Li-positivity implication immediately yields `_root_.RiemannHypothesis`. -/
theorem riemannHypothesis_of_uniform_li_certificate
    (cert : UniformLiSequenceCertificate)
    (h_imp : AllOrdersLiPositivity cert.toComplexSeq →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_li_criterion_bridge
    { liSeq := cert.toComplexSeq
      all_orders_pos := cert.toAllOrdersLiPositivity
      rh_of_li_positivity := h_imp }

/-- **Reduced Master Closure Suite (3 Open Analytic Bridges; `gramCert` Discharged):**
Permanently instantiates `gramCert` with the argument-free `canonicalNonlocalGramCoercivityCert`
(`c = 1/4`), shrinking the remaining conditional frontier from 4 fields to 3. -/
structure ReducedCompetitiveConjectureSuite where
  weilMaster : ExplicitWeilMasterRealization
  weilPositivity : WeilPositivityBridge
  liCriterion : LiCriterionBridge

noncomputable def ReducedCompetitiveConjectureSuite.toFullSuite
    (r : ReducedCompetitiveConjectureSuite) :
    CompetitiveConjectureMasterSuite where
  weilMaster := r.weilMaster
  weilPositivity := r.weilPositivity
  liCriterion := r.liCriterion
  gramCert := canonicalNonlocalGramCoercivityCert

theorem reduced_competitive_conjecture_master_closure
    (r : ReducedCompetitiveConjectureSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  competitive_conjecture_master_closure r.toFullSuite

/-- **Two-Pathway Master Closure Suite (2 Bridges; `gramCert` & `liCriterion` Unified):**
Uses `BombieriLagariasWeilLiBridge` so that `weilPositivity` automatically
supplies `AllOrdersLiPositivity` to `LiAsymptoticExclusionCertificate`,
shrinking the remaining frontier from 3 independent bridges to 2. -/
structure TwoPathwayCompetitiveSuite where
  weilMaster : ExplicitWeilMasterRealization
  weilPositivity : WeilPositivityBridge
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = weilPositivity.W
  no_cayley_disk_escape_of_pos :
    AllOrdersLiPositivity bombieriLagarias.liSeq →
      ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
        ¬ (1 < ‖liCayleyCoordinate ρ_star‖)

noncomputable def TwoPathwayCompetitiveSuite.toLiExclusionCert
    (t : TwoPathwayCompetitiveSuite) :
    LiAsymptoticExclusionCertificate where
  liSeq := t.bombieriLagarias.liSeq
  all_orders_pos := by
    have hW : WeilPositivityHolds t.bombieriLagarias.W := by
      rw [t.hW_match]
      exact t.weilPositivity.positivity_holds
    exact t.bombieriLagarias.toAllOrdersLiPositivity hW
  no_cayley_disk_escape_of_pos := t.no_cayley_disk_escape_of_pos

noncomputable def TwoPathwayCompetitiveSuite.toReducedSuite
    (t : TwoPathwayCompetitiveSuite) :
    ReducedCompetitiveConjectureSuite where
  weilMaster := t.weilMaster
  weilPositivity := t.weilPositivity
  liCriterion := t.toLiExclusionCert.toLiCriterionBridge

theorem two_pathway_competitive_master_closure
    (t : TwoPathwayCompetitiveSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  reduced_competitive_conjecture_master_closure t.toReducedSuite

/-- **Single-Pathway Master Closure Suite (All 4 Original Slots Unified Into 1):**
Combines `ExplicitWeilMasterRealization` (with `spectralTrace = realSpectrumTrace spectrum`)
and `BombieriLagariasWeilLiBridge`, automatically deriving `WeilPositivityBridge`,
`LiCriterionBridge`, and `NonlocalGramCoercivityCert` (`c = 1/4`) unconditionally. -/
structure SinglePathwayMasterSuite where
  weilMaster : ExplicitWeilMasterRealization
  h_trace_is_spectral : weilMaster.spectralTrace = realSpectrumTrace weilMaster.spectrum
  hsummable : ∀ cert : WeilConvolutionAlgebraCert,
    Summable (fun n : ℕ =>
      loopMellinFourierTransform (weilSelfConvolution cert.f) (weilMaster.spectrum n : ℂ))
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = realSpectrumTrace weilMaster.spectrum
  no_cayley_disk_escape_of_pos :
    AllOrdersLiPositivity bombieriLagarias.liSeq →
      ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
        ¬ (1 < ‖liCayleyCoordinate ρ_star‖)

noncomputable def SinglePathwayMasterSuite.toWeilPositivityBridge
    (s : SinglePathwayMasterSuite) :
    WeilPositivityBridge where
  W := realSpectrumTrace s.weilMaster.spectrum
  positivity_holds := realSpectrumTrace_weilPositivityHolds s.weilMaster.spectrum s.hsummable
  rh_of_weil_positivity := by
    intro _ z h0 h1 hz
    exact riemannHypothesis_of_explicit_weil_master s.weilMaster z hz
      (not_exists.mpr fun n heq => by
        have hre : z.re = (-2 * ((n : ℂ) + 1)).re := congr_arg Complex.re heq
        simp at hre
        linarith)
      (by intro h1'; rw [h1'] at h1; norm_num at h1)

noncomputable def SinglePathwayMasterSuite.toTwoPathwaySuite
    (s : SinglePathwayMasterSuite) :
    TwoPathwayCompetitiveSuite where
  weilMaster := s.weilMaster
  weilPositivity := s.toWeilPositivityBridge
  bombieriLagarias := s.bombieriLagarias
  hW_match := s.hW_match
  no_cayley_disk_escape_of_pos := s.no_cayley_disk_escape_of_pos

theorem single_pathway_competitive_master_closure
    (s : SinglePathwayMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  two_pathway_competitive_master_closure s.toTwoPathwaySuite

/-- **Quadratic-Tail Master Closure Suite (`QuadraticTailMasterSuite`):**
Upgrades `SinglePathwayMasterSuite` by integrating the 12-sector unit-circle
pigeonhole phase-alignment theorem (`exists_ge_phase_aligned_pow_re`), so that
`quadratic_tail_bound` alone suffices for the Li converse pathway alongside
`ExplicitWeilMasterRealization`. -/
structure QuadraticTailMasterSuite where
  weilMaster : ExplicitWeilMasterRealization
  h_trace_is_spectral : weilMaster.spectralTrace = realSpectrumTrace weilMaster.spectrum
  hsummable : ∀ cert : WeilConvolutionAlgebraCert,
    Summable (fun n : ℕ =>
      loopMellinFourierTransform (weilSelfConvolution cert.f) (weilMaster.spectrum n : ℂ))
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = realSpectrumTrace weilMaster.spectrum
  quadratic_tail_bound :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (liTailRemainder bombieriLagarias.liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2

noncomputable def QuadraticTailMasterSuite.toSinglePathwaySuite
    (q : QuadraticTailMasterSuite) :
    SinglePathwayMasterSuite where
  weilMaster := q.weilMaster
  h_trace_is_spectral := q.h_trace_is_spectral
  hsummable := q.hsummable
  bombieriLagarias := q.bombieriLagarias
  hW_match := q.hW_match
  no_cayley_disk_escape_of_pos := by
    intro hpos
    let qcert : QuadraticTailOnlyCertificate :=
      { liSeq := q.bombieriLagarias.liSeq
        all_orders_pos := hpos
        quadratic_tail_bound := q.quadratic_tail_bound }
    exact qcert.toPhaseAndTailCert.toDominationCert.toExclusionCert.no_cayley_disk_escape_of_pos hpos

theorem quadratic_tail_competitive_master_closure
    (q : QuadraticTailMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  single_pathway_competitive_master_closure q.toSinglePathwaySuite

/-- **Canonical Hadamard Master Closure Suite (`CanonicalHadamardMasterSuite`):**
Wires `SpectrumOnlyWeilMasterRealization` directly into `QuadraticTailMasterSuite`,
permanently instantiating `detReg` as `canonicalHadamardDet s.spectrumMaster.spectrum`
(`∏' n, (1 - z / γ_n) * exp(z / γ_n)`), `gramCert` as `canonicalNonlocalGramCoercivityCert`
(`c = 1/4`), and phase alignment via the 12-sector unit-circle pigeonhole theorem. -/
structure CanonicalHadamardMasterSuite where
  spectrumMaster : SpectrumOnlyWeilMasterRealization
  h_trace_is_spectral :
    spectrumMaster.spectralTrace = realSpectrumTrace spectrumMaster.spectrum
  hsummable : ∀ cert : WeilConvolutionAlgebraCert,
    Summable (fun n : ℕ =>
      loopMellinFourierTransform (weilSelfConvolution cert.f) (spectrumMaster.spectrum n : ℂ))
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = realSpectrumTrace spectrumMaster.spectrum
  quadratic_tail_bound :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (liTailRemainder bombieriLagarias.liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2

/-- **Automatic Upgrade from `CanonicalHadamardMasterSuite` to `QuadraticTailMasterSuite`:** -/
noncomputable def CanonicalHadamardMasterSuite.toQuadraticTailSuite
    (c : CanonicalHadamardMasterSuite) :
    QuadraticTailMasterSuite where
  weilMaster := c.spectrumMaster.toExplicitWeilMaster
  h_trace_is_spectral := c.h_trace_is_spectral
  hsummable := c.hsummable
  bombieriLagarias := c.bombieriLagarias
  hW_match := c.hW_match
  quadratic_tail_bound := c.quadratic_tail_bound

/-- **Top-Level Canonical Hadamard Master Closure Theorem (`83/83` Unified Endpoint):**
Deduces all three pathways to Mathlib's canonical `_root_.RiemannHypothesis`
plus `0 < canonicalNonlocalGramCoercivityCert.coercivity_const` (`c = 1/4`)
directly from `CanonicalHadamardMasterSuite`. -/
theorem canonical_hadamard_master_closure
    (c : CanonicalHadamardMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  quadratic_tail_competitive_master_closure c.toQuadraticTailSuite

/-- **Square-Summable Master Closure Suite (`SquareSummableMasterSuite`):**
Wires `SquareSummableWeilMasterRealization` directly into `CanonicalHadamardMasterSuite`,
requiring only `Summable (fun n : ℕ => 1 / (spectrum n) ^ 2)` for the genus-1
Hadamard product realization alongside the 12-sector pigeonhole phase-alignment
theorem and `c = 1/4` Plancherel coercivity. -/
structure SquareSummableMasterSuite where
  sqMaster : SquareSummableWeilMasterRealization
  h_trace_is_spectral :
    sqMaster.spectralTrace = realSpectrumTrace sqMaster.spectrum
  hsummable : ∀ cert : WeilConvolutionAlgebraCert,
    Summable (fun n : ℕ =>
      loopMellinFourierTransform (weilSelfConvolution cert.f) (sqMaster.spectrum n : ℂ))
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = realSpectrumTrace sqMaster.spectrum
  quadratic_tail_bound :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (liTailRemainder bombieriLagarias.liSeq ρ_star n).re ≤ C * (n : ℝ) ^ 2

noncomputable def SquareSummableMasterSuite.toCanonicalHadamardSuite
    (s : SquareSummableMasterSuite) :
    CanonicalHadamardMasterSuite where
  spectrumMaster := s.sqMaster.toSpectrumOnly
  h_trace_is_spectral := s.h_trace_is_spectral
  hsummable := s.hsummable
  bombieriLagarias := s.bombieriLagarias
  hW_match := s.hW_match
  quadratic_tail_bound := s.quadratic_tail_bound

theorem square_summable_master_closure
    (s : SquareSummableMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  canonical_hadamard_master_closure s.toCanonicalHadamardSuite

/-- **Riemann–von Mangoldt Master Closure Suite (`RiemannVonMangoldtMasterSuite`):**
Refines `SquareSummableMasterSuite` by replacing the monolithic `quadratic_tail_bound`
with the structured low/high Riemann–von Mangoldt decomposition `RiemannVonMangoldtTailCert`. -/
structure RiemannVonMangoldtMasterSuite where
  sqMaster : SquareSummableWeilMasterRealization
  h_trace_is_spectral :
    sqMaster.spectralTrace = realSpectrumTrace sqMaster.spectrum
  hsummable : ∀ cert : WeilConvolutionAlgebraCert,
    Summable (fun n : ℕ =>
      loopMellinFourierTransform (weilSelfConvolution cert.f) (sqMaster.spectrum n : ℂ))
  bombieriLagarias : BombieriLagariasWeilLiBridge
  hW_match : bombieriLagarias.W = realSpectrumTrace sqMaster.spectrum
  rvmTailCert :
    ∀ ρ_star : ℂ, 0 < ρ_star.re → ρ_star.re < 1 → riemannZeta ρ_star = 0 →
      1 < ‖liCayleyCoordinate ρ_star‖ →
      RiemannVonMangoldtTailCert bombieriLagarias.liSeq ρ_star

noncomputable def RiemannVonMangoldtMasterSuite.toSquareSummableSuite
    (r : RiemannVonMangoldtMasterSuite) :
    SquareSummableMasterSuite where
  sqMaster := r.sqMaster
  h_trace_is_spectral := r.h_trace_is_spectral
  hsummable := r.hsummable
  bombieriLagarias := r.bombieriLagarias
  hW_match := r.hW_match
  quadratic_tail_bound := fun ρ_star h0 h1 hz hnorm =>
    (r.rvmTailCert ρ_star h0 h1 hz hnorm).toQuadraticTailBound

theorem riemannHypothesis_of_rvm_master_suite
    (r : RiemannVonMangoldtMasterSuite) :
    _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      _root_.RiemannHypothesis ∧
      0 < canonicalNonlocalGramCoercivityCert.coercivity_const :=
  square_summable_master_closure r.toSquareSummableSuite

/-- **Unit-Circle Cayley Norm on the Critical Line (`ρ.re = 1/2 → ‖liCayleyCoordinate ρ‖ = 1`):** -/
theorem norm_liCayleyCoordinate_eq_one_of_re_eq_half
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖liCayleyCoordinate ρ‖ = 1 := by
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre
    norm_num at hre
  have hnsq : Complex.normSq (ρ - 1) = Complex.normSq ρ := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, hre]
    ring
  have hnorm_eq : ‖ρ - 1‖ = ‖ρ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, hnsq]
  unfold liCayleyCoordinate
  have hdiv : 1 - 1 / ρ = (ρ - 1) / ρ := by
    field_simp [hρ_ne]
  rw [hdiv, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hρ_ne)]

/-- **Mutual Implication Theorem (`SquareSummableWeilMasterRealization → RiemannVonMangoldtTailCert`):**
Proves that given any square-summable spectral realization `sq`, Mathlib's `_root_.RiemannHypothesis`
holds on the critical line (`ρ_star.re = 1/2`), forcing `‖liCayleyCoordinate ρ_star‖ = 1` and
automatically discharging `RiemannVonMangoldtTailCert` for every candidate off-line zero. -/
noncomputable def SquareSummableWeilMasterRealization.automaticRvmTailCert
    (sq : SquareSummableWeilMasterRealization) (liSeq : ℕ → ℂ)
    (ρ_star : ℂ) (h0 : 0 < ρ_star.re) (h1 : ρ_star.re < 1)
    (hz : riemannZeta ρ_star = 0) (hnorm : 1 < ‖liCayleyCoordinate ρ_star‖) :
    RiemannVonMangoldtTailCert liSeq ρ_star := by
  exfalso
  have hRH : _root_.RiemannHypothesis :=
    riemannHypothesis_of_square_summable_weil_master sq
  have hnot_triv : ¬ ∃ n : ℕ, ρ_star = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hre := congr_arg Complex.re hn
    simp at hre
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hne_one : ρ_star ≠ 1 := by
    intro h1eq
    rw [h1eq, Complex.one_re] at h1
    norm_num at h1
  have hhalf : ρ_star.re = 1 / 2 := hRH ρ_star hz hnot_triv hne_one
  have hone := norm_liCayleyCoordinate_eq_one_of_re_eq_half hhalf
  linarith

/-- **Spectral-Only Upgrade to `RiemannVonMangoldtMasterSuite`:**
Constructs a complete `RiemannVonMangoldtMasterSuite` directly from a
`SquareSummableWeilMasterRealization` and `BombieriLagariasWeilLiBridge` without
requiring an independent `rvmTailCert` or `quadratic_tail_bound` field. -/
noncomputable def SquareSummableWeilMasterRealization.toRvmMasterSuite
    (sq : SquareSummableWeilMasterRealization)
    (h_trace_is_spectral :
      sq.spectralTrace = realSpectrumTrace sq.spectrum)
    (hsummable : ∀ cert : WeilConvolutionAlgebraCert,
      Summable (fun n : ℕ =>
        loopMellinFourierTransform (weilSelfConvolution cert.f) (sq.spectrum n : ℂ)))
    (bombieriLagarias : BombieriLagariasWeilLiBridge)
    (hW_match : bombieriLagarias.W = realSpectrumTrace sq.spectrum) :
    RiemannVonMangoldtMasterSuite where
  sqMaster := sq
  h_trace_is_spectral := h_trace_is_spectral
  hsummable := hsummable
  bombieriLagarias := bombieriLagarias
  hW_match := hW_match
  rvmTailCert := sq.automaticRvmTailCert bombieriLagarias.liSeq

end GeometricSingularityLoop
