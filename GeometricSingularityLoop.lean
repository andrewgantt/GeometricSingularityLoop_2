import GeometricSingularityLoop.MTheoryControlCompactification
import GeometricSingularityLoop.MTheoryThreeFormChernSimons
import GeometricSingularityLoop.M2M5BraneLoopProjection
import GeometricSingularityLoop.MTheoryWebOfDualities
import GeometricSingularityLoop.SupergravityGravitinoSpinorBridge
import GeometricSingularityLoop.GTOM11DCrossTheoryClosure

/-!
# GeometricSingularityLoop — Top-Level Repository Theorems
## Root Entry Point for the GTOM-11D Cross-Theory Correspondence Pipeline

Importing `GeometricSingularityLoop` exports all machine-verified theorems
bridging 11D Supergravity and M-Theory compactifications ($M_{11} = M_4 \times K_7$)
to the 11D GTOM hierarchical control manifold ($D_1\text{--}D_{11}$).
-/

namespace GeometricSingularityLoop

open MTheoryBridge
open MTheoryThreeForm
open M2M5Projection
open MTheoryDualities
open SupergravitySpinorBridge
open GTOM11DGrandClosure

noncomputable section

/-- **Top-Level Theorem 1 (Control Metric Positivity & Equilibrium):**
The 2D GTOM pullback control metric $\mathcal{G}_{IJ}$ is strictly positive-definite
on $(0, 1)^2$ and its Levi-Civita connection vanishes at the self-dual midpoint $(1/2, 1/2)$. -/
theorem top_level_11d_control_positivity
    {c_phi c_theta beta gamma lam5 Lam11 : ℝ}
    (hc_phi : 0 < c_phi) (hc_theta : 0 < c_theta)
    (hb : beta ≠ 0) (hg : gamma ≠ 0)
    (hl0 : 0 < lam5) (hl1 : lam5 < 1)
    (hL0 : 0 < Lam11) (hL1 : Lam11 < 1) :
    0 < G55 c_phi beta gamma lam5 ∧
    0 < G11_11 c_theta Lam11 ∧
    Gamma5_55 (1 / 2) = 0 ∧
    Gamma11_11_11 (1 / 2) = 0 :=
  ⟨G55_pos hc_phi hb hg hl0 hl1,
   G11_11_pos hc_theta hL0 hL1,
   connection_equilibrium_at_half.1,
   connection_equilibrium_at_half.2⟩

/-- **Top-Level Theorem 2 (Tachyon-Free Vacuum Stabilization):**
The flux-stabilized $D_5$ vacuum $\lambda_5^*$ lies strictly inside $(0, 1)$ and both
canonical moduli squared masses $m_5^2$ and $m_{11}^2$ are strictly positive. -/
theorem top_level_11d_tachyon_free_vacua
    {V5 V11 beta gamma c_phi c_theta nu p q : ℝ}
    (hV5 : 0 < V5) (hV11 : 0 < V11)
    (hb : beta ≠ 0) (hg : gamma ≠ 0)
    (hc_phi : 0 < c_phi) (hc_theta : 0 < c_theta)
    (hnu : 0 < nu) (hp : 0 < p) (hq : 0 < q) :
    0 < lam5_star nu p q ∧
    lam5_star nu p q < 1 ∧
    0 < m5_sq V5 beta gamma c_phi nu p q ∧
    0 < m11_sq V11 c_theta :=
  ⟨(lam5_star_in_unit_interval hnu hp hq).1,
   (lam5_star_in_unit_interval hnu hp hq).2,
   m5_sq_pos hV5 hb hg hc_phi hnu hp hq,
   m11_sq_pos hV11 hc_theta⟩

/-- **Top-Level Theorem 3 (3-Form Flux Parity & M2/M5 Brane Loop Wrapping):**
11D supergravity Chern–Simons parity inversion, $D_{11}$ flux minimization at $1/2$,
DNT brane quantization, positive 1D GTOM loop tension, and sub-Planck BPS saturation
hold across the bridge. -/
theorem top_level_11d_flux_and_branes
    {V11 T_M2 R_c kappa11 M Z c g : ℝ}
    (hV11 : 0 < V11) (hTM2 : 0 < T_M2) (hRc : 0 < R_c) (hk11 : 0 < kappa11)
    (hBPS : |Z| ≤ M) :
    chernSimonsDensity (parityInvert3Form c) (parityInvert4Form g) =
      -chernSimonsDensity c g ∧
    V_flux_D11 V11 (1 / 2) = 0 ∧
    T_M2 * dualM5Tension T_M2 kappa11 = dntQuantizationProduct 1 kappa11 ∧
    0 < wrappedLoopTension T_M2 R_c ∧
    0 ≤ bpsExcessEnergySq M Z :=
  ⟨chernSimons_parity_odd c g,
   (V_flux_D11_eq_zero_iff hV11).mpr rfl,
   dnt_fundamental_identity (ne_of_gt hTM2) (ne_of_gt hk11),
   wrappedLoopTension_pos hTM2 hRc,
   bps_nonneg_of_abs_le hBPS⟩

/-- **Top-Level Theorem 4 (10D/11D Dualities & 32-Supercharge SUSY Balance):**
T-duality self-dual radius invariance, GTOM $D_{11}$ parity involution, $32 = 4 \times 8$
supercharge factorization, and boson-fermion vacuum cancellation hold simultaneously. -/
theorem top_level_11d_dualities_and_susy
    {alpha_prime R E_bos E_ferm : ℝ}
    (hR : R ≠ 0) (hRfix : R ^ 2 = alpha_prime)
    (hSUSY : E_ferm = -E_bos) :
    tDualRadius alpha_prime R = R ∧
    gtomParityDual (1 / 2) = 1 / 2 ∧
    spinorDimM4 * spinorDimK7 = supercharges11D ∧
    susyNetVacuumEnergy E_bos E_ferm = 0 := by
  have hfix := self_dual_fixed_points hR hRfix
  exact ⟨hfix.1, hfix.2.2, supercharge_factorization, susy_vacuum_energy_vanishes hSUSY⟩

/-- **Top-Level Master Theorem (`top_level_gtom_11d_grand_closure`):**
Root repository entry theorem unifying all five layers of the GTOM-11D
Cross-Theory Correspondence Pipeline into a single machine-verified statement. -/
theorem top_level_gtom_11d_grand_closure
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
     susyNetVacuumEnergy E_bos E_ferm = 0) :=
  gtom_11d_cross_theory_grand_closure
    hc_phi hc_theta hb hg hl0 hl1 hL0 hL1
    hV5 hV11 hnu hp hq hTM2 hRc hk11 hBPS hR hRfix hSUSY

end
end GeometricSingularityLoop
