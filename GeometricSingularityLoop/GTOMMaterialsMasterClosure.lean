module

public import GeometricSingularityLoop.LatticeSU3MassGapToy
public import GeometricSingularityLoop.OsterwalderSchraderReflection
public import GeometricSingularityLoop.RGRemainderContraction
public import GeometricSingularityLoop.StrongColorSU3Extension
public import GeometricSingularityLoop.ContinuumSchwingerSO4
public import GeometricSingularityLoop.BlochFloquetPeriodicManifold
public import GeometricSingularityLoop.CrystallographicGroupAction
public import GeometricSingularityLoop.NonHermitianSkinEffect

@[expose] public section

noncomputable section
namespace GeometricSingularityLoop.MaterialsPhysics
structure MaterialsRoadmapCertificates where
  cfg : LatticeGaugeConfig
  psi : ℝ
  kernel : ℝ
  h_kernel : 0 ≤ kernel
  rg : RGStep
  h_rg_strict : 0 < rg.remainder_norm
  g_strong : ℝ
  h_g_ne : g_strong ≠ 0
  m_mass : ℝ
  h_m_ne : m_mass ≠ 0
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  E0 : ℝ
  t_hop : ℝ
  a_lat : ℝ
  h_a_ne : a_lat ≠ 0
  k_wave : ℝ
  lam_cryst : ℝ
  cx : ℝ
  cy : ℝ
  beta_skin : ℝ
  psi0_skin : ℝ
  n_site : ℕ
  h_skin_pos : 0 < beta_skin
  h_skin_lt : beta_skin < 1
  h_psi0_pos : 0 < psi0_skin
  h_n_pos : 0 < n_site
theorem mod32_verify_all_nine_expansion_modules (c : MaterialsRoadmapCertificates) :
    (0 < latticeMassGap c.cfg) ∧
    (0 ≤ osInnerProduct c.psi c.psi c.kernel) ∧
    (nextRGRemainder c.rg < c.rg.remainder_norm) ∧
    (0 < su3QuadraticCasimir c.g_strong) ∧
    (0 < schwingerTwoPoint c.m_mass (euclideanNormSq4D c.x0 c.x1 c.x2 c.x3)) ∧
    (blochDispersion c.E0 c.t_hop c.a_lat (c.k_wave + 2 * Real.pi / c.a_lat) =
      blochDispersion c.E0 c.t_hop c.a_lat c.k_wave) ∧
    (crystalPotential2D c.lam_cryst (-c.cy) c.cx = crystalPotential2D c.lam_cryst c.cx c.cy) ∧
    (skinModeAmplitude c.beta_skin c.psi0_skin c.n_site < c.psi0_skin) :=
  ⟨mod24_lattice_mass_gap_positive c.cfg,
   mod25_os_reflection_positivity c.psi c.kernel c.h_kernel,
   mod26_rg_contraction_bound c.rg c.h_rg_strict,
   mod27_su3_casimir_strict_pos c.g_strong c.h_g_ne,
   mod28_schwinger_so4_positivity c.m_mass c.x0 c.x1 c.x2 c.x3 c.h_m_ne,
   mod29_bloch_reciprocal_periodicity c.E0 c.t_hop c.a_lat c.k_wave c.h_a_ne,
   mod30_c4_point_group_invariance c.lam_cryst c.cx c.cy,
   mod31_skin_edge_localization c.beta_skin c.psi0_skin c.n_site c.h_skin_pos c.h_skin_lt c.h_psi0_pos c.h_n_pos⟩
end GeometricSingularityLoop.MaterialsPhysics

end
