module

public import GeometricSingularityLoop.VerticalContourPrimeArchimedeanBridge
public import GeometricSingularityLoop.PaleyWienerPositivityBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology Set

/-- **Asymptotic Cauchy–Weil Contour Package for Paley–Wiener Test Functions:** -/
structure PaleyWienerContourSequence where
  box : ℕ → GuinandWeilBox
  hσ_const : ∀ k : ℕ, (box k).σ₀ = (box 0).σ₀
  hT_lim : Tendsto (fun k : ℕ => (box k).T) atTop atTop
  zeroSet : ∀ k : ℕ, BoxEnclosedZeroSet (box k)
  h_cauchy_residue :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilRectIntegral (box k) (weilZetaContourIntegrand pw) =
        finiteZeroSpectralSum pw.f (zeroSet k).zeros -
          (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)
  h_vertical_trace :
    ∀ (k : ℕ) (pw : PaleyWienerTestFunction),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          guinandWeilVerticalIntegral (box k) (weilZetaContourIntegrand pw) =
        2 * finiteZeroSpectralSum pw.f (zeroSet k).zeros -
          2 * (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)
  C_zeta : ℝ
  hC_nonneg : 0 ≤ C_zeta
  hzeta_bot :
    ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + (-(box k).T : ℝ) * Complex.I)‖ ≤
        C_zeta * Real.log (box k).T ^ 2
  hzeta_top :
    ∀ (k : ℕ) (x : ℝ), x ∈ Icc (box k).leftRe (box k).rightRe →
      ‖zetaLogDeriv ((x : ℂ) + ((box k).T : ℝ) * Complex.I)‖ ≤
        C_zeta * Real.log (box k).T ^ 2

/-- **Canonical Truncated Residue Family Induced by `PaleyWienerContourSequence`:** -/
noncomputable def PaleyWienerContourSequence.residue
    (seq : PaleyWienerContourSequence) (k : ℕ) :
    PaleyWienerTruncatedResidue (seq.box k) :=
  mkPaleyWienerTruncatedResidueFromVerticalDecomposition
    (seq.box k)
    (seq.zeroSet k)
    (seq.h_cauchy_residue k)
    (seq.h_vertical_trace k)
    ⟨seq.C_zeta, seq.hC_nonneg, seq.hzeta_bot k, seq.hzeta_top k⟩

/-- **Uniform Horizontal Bound Across All Contour Heights `k : ℕ`:** -/
theorem PaleyWienerContourSequence.uniform_horizontal_bound
    (seq : PaleyWienerContourSequence) (pw : PaleyWienerTestFunction) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖(seq.residue k).horizontalError pw‖ ≤
        C * Real.log (seq.box k).T ^ 2 *
          (pw.stripDecayConst (seq.box k).σ₀ 3 * (seq.box k).T⁻¹ ^ 3) := by
  refine ⟨(2 * Real.pi)⁻¹ * (4 * (seq.box 0).σ₀ * seq.C_zeta), ?_, ?_⟩
  · have hσ0 : 0 < (seq.box 0).σ₀ := by linarith [(seq.box 0).hσ₀]
    have hC := seq.hC_nonneg
    positivity
  · intro k
    unfold PaleyWienerContourSequence.residue mkPaleyWienerTruncatedResidueFromVerticalDecomposition
      mkPaleyWienerTruncatedResidueFromContour
    dsimp only
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hbound := norm_guinandWeilHorizontalIntegral_zeta_le (seq.box k) pw seq.hC_nonneg
      (seq.hzeta_bot k) (seq.hzeta_top k)
    rw [seq.hσ_const k] at hbound ⊢
    calc (2 * Real.pi)⁻¹ * ‖guinandWeilHorizontalIntegral (seq.box k) (weilZetaContourIntegrand pw)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((4 * (seq.box 0).σ₀ * seq.C_zeta) * Real.log (seq.box k).T ^ 2 *
              (pw.stripDecayConst (seq.box 0).σ₀ 3 * (seq.box k).T⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (2 * Real.pi)⁻¹ * (4 * (seq.box 0).σ₀ * seq.C_zeta) * Real.log (seq.box k).T ^ 2 *
            (pw.stripDecayConst (seq.box 0).σ₀ 3 * (seq.box k).T⁻¹ ^ 3) := by ring

/-- **Master Paley–Wiener Explicit Formula Convergence Theorem:** -/
theorem PaleyWienerContourSequence.tendsto_explicit_formula
    (seq : PaleyWienerContourSequence) (pw : PaleyWienerTestFunction) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum pw.f (seq.zeroSet k).zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)) :=
  PaleyWienerTruncatedResidue.tendsto_finiteZeroSpectralSum
    seq.residue seq.hT_lim pw (seq.uniform_horizontal_bound pw) seq.hσ_const

/-- **Self-Convolution Explicit Formula & Critical-Line Nonnegativity Closure:** -/
theorem PaleyWienerContourSequence.tendsto_selfConvolution_explicit_formula
    (seq : PaleyWienerContourSequence)
    (pw F : PaleyWienerTestFunction)
    (hF : F.f = weilSelfConvolution pw.f)
    (h_conv : ∀ z : ℂ,
      loopMellinFourierTransform (weilSelfConvolution pw.f) z =
        loopMellinFourierTransform pw.f z *
          loopMellinFourierTransform (weilInvolution pw.f) z) :
    Tendsto
      (fun k : ℕ => finiteZeroSpectralSum (weilSelfConvolution pw.f) (seq.zeroSet k).zeros)
      atTop
      (𝓝 (explicitArchimedeanTrace (weilSelfConvolution pw.f) -
            explicitPrimeOrbitTrace (weilSelfConvolution pw.f))) ∧
    (∀ t : ℝ,
      (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).im = 0 ∧
        0 ≤ (loopMellinFourierTransform (weilSelfConvolution pw.f) (t : ℂ)).re) := by
  refine ⟨?_, pw.selfConvolution_nonneg_on_critical_line h_conv⟩
  have hlim := seq.tendsto_explicit_formula F
  rw [hF] at hlim
  exact hlim

end GeometricSingularityLoop
