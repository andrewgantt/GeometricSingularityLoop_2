module

public import GeometricSingularityLoop.MTheoryControlCompactification
public import GeometricSingularityLoop.MTheoryThreeFormChernSimons
public import GeometricSingularityLoop.M2M5BraneLoopProjection
public import GeometricSingularityLoop.MTheoryWebOfDualities
public import GeometricSingularityLoop.SupergravityGravitinoSpinorBridge

@[expose] public section


namespace GeometricSingularityLoop.GTOM11DGrandClosure

open MTheoryBridge
open MTheoryThreeForm
open M2M5Projection
open MTheoryDualities
open SupergravitySpinorBridge

noncomputable section

theorem gtom_11d_cross_theory_grand_closure
    {c_phi c_theta beta gamma lam5 Lam11 : ℝ}
    {V5 V11 nu p q : ℝ}
    {T_M2 R_c kappa11 M Z : ℝ}
    {alpha_prime R : ℝ}
    {c g E_bos E_ferm : ℝ}
    (hc_phi : 0 < c_phi) (hc_theta : 0 < c_theta)
    (hb : beta ≠ 0) (hg : gamma ≠ 0)
    (hl0 : 0 < lam5) (hl1 : lam5 < 1)
    (hL0 : 0 < Lam11) (hL1 : Lam11 < 1)
    (hV5 : 0 < V5) (hV11 : 0 < V11)
    (hnu : 0 < nu) (hp : 0 < p) (hq : 0 < q)
    (hTM2 : 0 < T_M2) (hRc : 0 < R_c) (hk11 : 0 < kappa11)
    (hBPS : |Z| ≤ M)
    (hR : R ≠ 0) (hRfix : R ^ 2 = alpha_prime)
    (hSUSY : E_ferm = -E_bos) :
    (0 < G55 c_phi beta gamma lam5 ∧
     0 < G11_11 c_theta Lam11 ∧
     Gamma5_55 (1 / 2) = 0 ∧
     Gamma11_11_11 (1 / 2) = 0) ∧
    (0 < lam5_star nu p q ∧
     lam5_star nu p q < 1 ∧
     0 < m5_sq V5 beta gamma c_phi nu p q ∧
     0 < m11_sq V11 c_theta) ∧
    (chernSimonsDensity (parityInvert3Form c) (parityInvert4Form g) =
       -chernSimonsDensity c g ∧
     V_flux_D11 V11 (1 / 2) = 0) ∧
    (T_M2 * dualM5Tension T_M2 kappa11 = dntQuantizationProduct 1 kappa11 ∧
     0 < wrappedLoopTension T_M2 R_c ∧
     0 ≤ bpsExcessEnergySq M Z) ∧
    (tDualRadius alpha_prime R = R ∧
     gtomParityDual (1 / 2) = 1 / 2 ∧
     spinorDimM4 * spinorDimK7 = supercharges11D ∧
     susyNetVacuumEnergy E_bos E_ferm = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨G55_pos hc_phi hb hg hl0 hl1,
           G11_11_pos hc_theta hL0 hL1,
           connection_equilibrium_at_half.1,
           connection_equilibrium_at_half.2⟩
  · exact ⟨(lam5_star_in_unit_interval hnu hp hq).1,
           (lam5_star_in_unit_interval hnu hp hq).2,
           m5_sq_pos hV5 hb hg hc_phi hnu hp hq,
           m11_sq_pos hV11 hc_theta⟩
  · exact ⟨chernSimons_parity_odd c g,
           (V_flux_D11_eq_zero_iff hV11).mpr rfl⟩
  · exact ⟨dnt_fundamental_identity (ne_of_gt hTM2) (ne_of_gt hk11),
           wrappedLoopTension_pos hTM2 hRc,
           bps_nonneg_of_abs_le hBPS⟩
  · have hfix := self_dual_fixed_points hR hRfix
    exact ⟨hfix.1,
           hfix.2.2,
           supercharge_factorization,
           susy_vacuum_energy_vanishes hSUSY⟩

end
end GeometricSingularityLoop.GTOM11DGrandClosure

end
