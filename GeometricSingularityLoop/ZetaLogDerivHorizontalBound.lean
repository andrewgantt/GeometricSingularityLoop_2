module

public import GeometricSingularityLoop.CauchyContourResidueBridge

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology Set

/-- **Logarithmic Derivative of the Riemann Zeta Function (`ζ'(s) / ζ(s)`):** -/
noncomputable def zetaLogDeriv (s : ℂ) : ℂ :=
  _root_.deriv riemannZeta s / riemannZeta s

/-- **Horizontal Contour Integrand (`(ζ'(s) / ζ(s)) * f̂((s - 1/2)/I)`):** -/
noncomputable def weilZetaContourIntegrand (pw : PaleyWienerTestFunction) (s : ℂ) : ℂ :=
  zetaLogDeriv s * loopMellinFourierTransform pw.f (criticalStripToSpectral s)

/-- **Pointwise Horizontal Edge Bound (`‖(ζ'/ζ)(s) * f̂(z)‖ ≤ (C_ζ * log^2 T) * (C_3 * T⁻¹^3)`):**
Combines any logarithmic-squared bound `‖zetaLogDeriv s‖ ≤ C_ζ * log^2 T` on `|s.im| = T`
with the `k = 3` Paley–Wiener horizontal decay theorem from Module 97. -/
theorem norm_weilZetaContourIntegrand_le_of_horizontal
    (pw : PaleyWienerTestFunction) {s : ℂ} {σ₀ T C_zeta : ℝ}
    (hT : 0 < T)
    (hC : 0 ≤ C_zeta)
    (hre : |s.re - 1 / 2| ≤ σ₀)
    (him : |s.im| = T)
    (hzeta : ‖zetaLogDeriv s‖ ≤ C_zeta * Real.log T ^ 2) :
    ‖weilZetaContourIntegrand pw s‖ ≤
      (C_zeta * Real.log T ^ 2) * (pw.stripDecayConst σ₀ 3 * T⁻¹ ^ 3) := by
  unfold weilZetaContourIntegrand
  rw [norm_mul]
  have hpw := norm_loopMellinFourierTransform_horizontal_decay pw hT hre him 3
  exact mul_le_mul hzeta hpw (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))

/-- **Total Horizontal Contour Integral Bound on `GuinandWeilBox`:**
Applies `norm_guinandWeilHorizontalIntegral_le` (Module 100) to bound the full horizontal
contour integral `guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)` by
`(4 * box.σ₀ * C_zeta) * log(box.T)^2 * (stripDecayConst box.σ₀ 3 * box.T⁻¹^3)`. -/
theorem norm_guinandWeilHorizontalIntegral_zeta_le
    (box : GuinandWeilBox) (pw : PaleyWienerTestFunction) {C_zeta : ℝ}
    (hC : 0 ≤ C_zeta)
    (hzeta_bot : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖zetaLogDeriv ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2)
    (hzeta_top : ∀ x ∈ Icc box.leftRe box.rightRe,
      ‖zetaLogDeriv ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2) :
    ‖guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)‖ ≤
      (4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
        (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3) := by
  have hM :=
    norm_guinandWeilHorizontalIntegral_le box (weilZetaContourIntegrand pw)
      (M := (C_zeta * Real.log box.T ^ 2) * (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3))
      (fun x hx => by
        refine norm_weilZetaContourIntegrand_le_of_horizontal pw box.hT hC
          (horiz_point_re_sub_half_abs_le box hx (-box.T)) ?_ (hzeta_bot x hx)
        simp [abs_of_pos box.hT])
      (fun x hx => by
        refine norm_weilZetaContourIntegrand_le_of_horizontal pw box.hT hC
          (horiz_point_re_sub_half_abs_le box hx box.T) ?_ (hzeta_top x hx)
        simp [abs_of_pos box.hT])
  calc ‖guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)‖
      ≤ 4 * box.σ₀ *
          ((C_zeta * Real.log box.T ^ 2) * (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3)) := hM
    _ = (4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
          (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3) := by ring

/-- **Constructing `PaleyWienerTruncatedResidue` Directly from Rectangular Contour Integrals:**
Defines `horizontalError pw` explicitly as `(2 * π * I)⁻¹ * guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)`
and discharges `horizontal_bound` unconditionally from `norm_guinandWeilHorizontalIntegral_zeta_le`. -/
noncomputable def mkPaleyWienerTruncatedResidueFromContour
    (box : GuinandWeilBox)
    (zeroSet : BoxEnclosedZeroSet box)
    (h_residue_balance :
      ∀ pw : PaleyWienerTestFunction,
        finiteZeroSpectralSum pw.f zeroSet.zeros +
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)) =
          explicitArchimedeanTrace pw.f - explicitPrimeOrbitTrace pw.f)
    (h_zeta_horiz :
      ∃ C_zeta : ℝ, 0 ≤ C_zeta ∧
        (∀ x ∈ Icc box.leftRe box.rightRe,
          ‖zetaLogDeriv ((x : ℂ) + (-box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2) ∧
        (∀ x ∈ Icc box.leftRe box.rightRe,
          ‖zetaLogDeriv ((x : ℂ) + (box.T : ℝ) * Complex.I)‖ ≤ C_zeta * Real.log box.T ^ 2)) :
    PaleyWienerTruncatedResidue box where
  zeroSet := zeroSet
  horizontalError pw :=
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)
  residue_balance := h_residue_balance
  horizontal_bound pw := by
    obtain ⟨C_zeta, hC0, hbot, htop⟩ := h_zeta_horiz
    have hσ_pos : 0 < box.σ₀ := by linarith [box.hσ₀]
    refine ⟨(2 * Real.pi)⁻¹ * (4 * box.σ₀ * C_zeta), by positivity, ?_⟩
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hbound := norm_guinandWeilHorizontalIntegral_zeta_le box pw hC0 hbot htop
    calc (2 * Real.pi)⁻¹ * ‖guinandWeilHorizontalIntegral box (weilZetaContourIntegrand pw)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
              (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (2 * Real.pi)⁻¹ * (4 * box.σ₀ * C_zeta) * Real.log box.T ^ 2 *
            (pw.stripDecayConst box.σ₀ 3 * box.T⁻¹ ^ 3) := by ring

end GeometricSingularityLoop
