module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section


noncomputable section
namespace GeometricSingularityLoop.Milestone60

structure SixtyModuleRoadmapCert where
  θ_loop : ℝ
  c_cal : ℝ
  c_sharp : ℝ
  hc_pos : 0 < c_cal
  hc_bound : c_cal < c_sharp
  σ₁ : ℝ
  σ₂ : ℝ
  σ₃ : ℝ
  σ₄ : ℝ
  σ₅ : ℝ
  σ₆ : ℝ
  hσ₁_lo : (0.0230 : ℝ) ≤ σ₁
  hσ₁_hi : σ₁ ≤ (0.0232 : ℝ)
  hσ₂_lo : (-0.0463 : ℝ) ≤ σ₂
  hσ₂_hi : σ₂ ≤ (-0.0460 : ℝ)
  hσ₃_lo : (-0.0002 : ℝ) ≤ σ₃
  hσ₃_hi : σ₃ ≤ (0.0000 : ℝ)
  hσ₄_lo : (0.0000 : ℝ) ≤ σ₄
  hσ₄_hi : σ₄ ≤ (0.0002 : ℝ)
  hσ₅_lo : (-0.0001 : ℝ) ≤ σ₅
  hσ₅_hi : σ₅ ≤ (0.0001 : ℝ)
  hσ₆_lo : (-0.0001 : ℝ) ≤ σ₆
  hσ₆_hi : σ₆ ≤ (0.0001 : ℝ)
  beta_lat : ℝ
  g_plaq : ℝ
  h_beta : 0 < beta_lat
  h_plaq : 0 < g_plaq
  rem_rg : ℝ
  gamma_rg : ℝ
  h_rem : 0 < rem_rg
  h_gam_pos : 0 < gamma_rg
  h_gam_lt : gamma_rg < 1
  beta_skin : ℝ
  psi0_skin : ℝ
  n_skin : ℕ
  h_skin_pos : 0 < beta_skin
  h_skin_lt : beta_skin < 1
  h_psi0_pos : 0 < psi0_skin
  h_nskin : 0 < n_skin
  chern_C : ℤ
  m_noether : ℝ
  R_noether : ℝ
  ω_noether : ℝ
  hm_n : 0 < m_noether
  hR_n : R_noether ≠ 0
  hω_n : 0 < ω_noether
  r_s : ℝ
  r_ext : ℝ
  hrs : 0 < r_s
  hr_ext : r_s < r_ext
  k_B : ℝ
  l_P : ℝ
  A_hor : ℝ
  T_temp : ℝ
  hkB : 0 < k_B
  hlP : l_P ≠ 0
  hA : 0 < A_hor
  hT : 0 < T_temp
  G_cosmo : ℝ
  ρ_cosmo : ℝ
  w_de : ℝ
  hG : 0 < G_cosmo
  hρ : 0 < ρ_cosmo
  hw : w_de < -(1 / 3 : ℝ)
  h_planck : ℝ
  e_charge : ℝ
  hh : 0 < h_planck
  he : 0 < e_charge
  κ_kdv : ℝ
  ν_visc : ℝ
  Ω_enst : ℝ
  hκ : 0 < κ_kdv
  hν : 0 < ν_visc
  hΩ : 0 < Ω_enst
  μ_higgs_sq : ℝ
  lam_higgs : ℝ
  g_weak : ℝ
  gp_hyper : ℝ
  hμ_h : μ_higgs_sq < 0
  hlam_h : 0 < lam_higgs
  hg_w : 0 < g_weak
  hgp_h : 0 < gp_hyper
  θ₁₂_ckm : ℝ
  θ₁₃_ckm : ℝ
  θ₂₃_ckm : ℝ
  δ_ckm : ℝ
  θ_pmns : ℝ
  dm_sq_nu : ℝ
  L_nu : ℝ
  E_nu : ℝ
  hdm_nu : 0 < dm_sq_nu
  hE_nu : 0 < E_nu
  N_f_qcd : ℕ
  Q_qcd : ℝ
  Λ_qcd : ℝ
  hNf_qcd : N_f_qcd ≤ 16
  hΛ_qcd : 0 < Λ_qcd
  hQ_qcd : Λ_qcd < Q_qcd
  m_cft : ℕ
  Δ_cft : ℝ
  hm_cft : 3 ≤ m_cft
  hΔ_cft : 0 < Δ_cft
  area_rt : ℝ
  L_ads : ℝ
  G_N_ads : ℝ
  hArea_rt : 0 < area_rt
  hL_ads : 0 < L_ads
  hGN_ads : 0 < G_N_ads
  d_qec : ℕ
  t_qec : ℕ
  hd_qec : 2 * t_qec + 1 ≤ d_qec
  eps_rg : ℝ
  b_rg : ℝ
  y_t_rg : ℝ
  η_rg : ℝ
  heps_rg : 0 < eps_rg
  hb_rg : 0 < b_rg
  hyt_rg : 0 < y_t_rg
  hη_rg : η_rg < 2

theorem mod60_gtom_sixty_module_grand_closure (cert : SixtyModuleRoadmapCert) :
    ((Real.cos cert.θ_loop) ^ 2 + (Real.sin cert.θ_loop) ^ 2 = 1) ∧
    (0 < cert.c_cal ∧ cert.c_cal < cert.c_sharp) ∧
    (0 < cert.σ₁ ∧ 0 < 2 * cert.σ₁ - cert.σ₂ ∧ 0 < 3 * cert.σ₁ - 3 * cert.σ₂ + cert.σ₃) ∧
    (0 < 4 * cert.σ₁ - 6 * cert.σ₂ + 4 * cert.σ₃ - cert.σ₄) ∧
    (0 < 5 * cert.σ₁ - 10 * cert.σ₂ + 10 * cert.σ₃ - 5 * cert.σ₄ + cert.σ₅) ∧
    (0 < 6 * cert.σ₁ - 15 * cert.σ₂ + 20 * cert.σ₃ - 15 * cert.σ₄ + 6 * cert.σ₅ - cert.σ₆) ∧
    (0 < cert.beta_lat * cert.g_plaq) ∧
    (cert.gamma_rg * cert.rem_rg < cert.rem_rg) ∧
    ((cert.beta_skin ^ cert.n_skin) * cert.psi0_skin < cert.psi0_skin) ∧
    (Real.cos (2 * Real.pi * (cert.chern_C : ℝ)) = 1) ∧
    (0 < cert.m_noether * cert.R_noether ^ 2 * cert.ω_noether) ∧
    (0 < 1 - cert.r_s / cert.r_ext ∧ 1 - cert.r_s / cert.r_ext < 1) ∧
    (0 < (cert.k_B * cert.A_hor) / (4 * cert.l_P ^ 2) ∧ 0 < cert.k_B * cert.T_temp * Real.log 2) ∧
    (0 < -((4 * Real.pi * cert.G_cosmo * cert.ρ_cosmo) / 3) * (1 + 3 * cert.w_de)) ∧
    (0 < cert.h_planck / (2 * cert.e_charge)) ∧
    (-(32 / 5 : ℝ) * cert.κ_kdv ^ 5 < 0 ∧ -2 * cert.ν_visc * cert.Ω_enst < 0) ∧
    (0 < cert.h_planck * cert.ω_noether * ((0 : ℕ) + (1 / 2 : ℝ))) ∧
    (6 * (1 / 3 : ℝ) ^ 3 + 3 * (-4 / 3 : ℝ) ^ 3 + 3 * (2 / 3 : ℝ) ^ 3 + 2 * (-1 : ℝ) ^ 3 + 1 * (2 : ℝ) ^ 3 = 0) ∧
    (0 < Real.sqrt (-cert.μ_higgs_sq / cert.lam_higgs) ∧
      (1 / 2 : ℝ) * cert.g_weak * Real.sqrt (-cert.μ_higgs_sq / cert.lam_higgs) =
      ((1 / 2 : ℝ) * Real.sqrt (cert.g_weak ^ 2 + cert.gp_hyper ^ 2) *
        Real.sqrt (-cert.μ_higgs_sq / cert.lam_higgs)) *
      (cert.g_weak / Real.sqrt (cert.g_weak ^ 2 + cert.gp_hyper ^ 2))) ∧
    ((Real.cos cert.θ₁₂_ckm * Real.cos cert.θ₁₃_ckm) ^ 2 +
      (Real.sin cert.θ₁₂_ckm * Real.cos cert.θ₁₃_ckm) ^ 2 +
      (Real.sin cert.θ₁₃_ckm) ^ 2 = 1) ∧
    ((1 - (Real.sin (2 * cert.θ_pmns)) ^ 2 * (Real.sin (cert.dm_sq_nu * cert.L_nu / (4 * cert.E_nu))) ^ 2) +
      ((Real.sin (2 * cert.θ_pmns)) ^ 2 * (Real.sin (cert.dm_sq_nu * cert.L_nu / (4 * cert.E_nu))) ^ 2) = 1 ∧
      0 < (4 * Real.pi * cert.E_nu) / cert.dm_sq_nu) ∧
    (0 < 11 - (2 / 3 : ℝ) * (cert.N_f_qcd : ℝ) ∧
      0 < (2 * Real.pi) / ((11 - (2 / 3 : ℝ) * (cert.N_f_qcd : ℝ)) * Real.log (cert.Q_qcd / cert.Λ_qcd))) ∧
    ((1 / 2 : ℝ) ≤ 1 - 6 / ((cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1)) ∧
      0 < 2 * Real.pi * Real.sqrt (((1 - 6 / ((cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1))) * cert.Δ_cft) / 6)) ∧
    (0 < cert.area_rt / (4 * cert.G_N_ads) ∧ 0 < (3 * cert.L_ads) / (2 * cert.G_N_ads)) ∧
    (cert.t_qec ≤ (cert.d_qec - 1) / 2) ∧
    (-cert.eps_rg * (cert.eps_rg / cert.b_rg) + cert.b_rg * (cert.eps_rg / cert.b_rg) ^ 2 = 0 ∧
      0 < (1 / cert.y_t_rg) * (2 - cert.η_rg)) := by
  have hσ1 := cert.hσ₁_lo; have hσ2 := cert.hσ₂_hi; have hσ3 := cert.hσ₃_lo
  have hσ4 := cert.hσ₄_hi; have hσ5 := cert.hσ₅_lo; have hσ6 := cert.hσ₆_hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.cos_sq_add_sin_sq cert.θ_loop
  · exact ⟨cert.hc_pos, cert.hc_bound⟩
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · linarith
  · linarith
  · linarith
  · exact mul_pos cert.h_beta cert.h_plaq
  · calc cert.gamma_rg * cert.rem_rg < 1 * cert.rem_rg := mul_lt_mul_of_pos_right cert.h_gam_lt cert.h_rem
      _ = cert.rem_rg := one_mul cert.rem_rg
  · have h_pow : cert.beta_skin ^ cert.n_skin < 1 :=
      pow_lt_one₀ (le_of_lt cert.h_skin_pos) cert.h_skin_lt (Nat.ne_of_gt cert.h_nskin)
    calc cert.beta_skin ^ cert.n_skin * cert.psi0_skin < 1 * cert.psi0_skin :=
          mul_lt_mul_of_pos_right h_pow cert.h_psi0_pos
      _ = cert.psi0_skin := one_mul cert.psi0_skin
  · have h_c : 2 * Real.pi * (cert.chern_C : ℝ) = 0 + (cert.chern_C : ℝ) * (2 * Real.pi) := by ring
    rw [h_c, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  · have hR2 : 0 < cert.R_noether ^ 2 := sq_pos_of_ne_zero cert.hR_n
    exact mul_pos (mul_pos cert.hm_n hR2) cert.hω_n
  · have hr_pos : 0 < cert.r_ext := lt_trans cert.hrs cert.hr_ext
    exact ⟨by have := (div_lt_one hr_pos).mpr cert.hr_ext; linarith,
           by have := div_pos cert.hrs hr_pos; linarith⟩
  · have hden : 0 < 4 * cert.l_P ^ 2 := by have := sq_pos_of_ne_zero cert.hlP; linarith
    exact ⟨div_pos (mul_pos cert.hkB cert.hA) hden,
           mul_pos (mul_pos cert.hkB cert.hT) (Real.log_pos (by norm_num))⟩
  · have hpref : 0 < (4 * Real.pi * cert.G_cosmo * cert.ρ_cosmo) / 3 := by
      have h1 : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
      have h2 : 0 < 4 * Real.pi * cert.G_cosmo * cert.ρ_cosmo := mul_pos (mul_pos h1 cert.hG) cert.hρ
      linarith
    have heos : 1 + 3 * cert.w_de < 0 := by linarith [cert.hw]
    nlinarith
  · exact div_pos cert.hh (by linarith [cert.he])
  · exact ⟨by have := pow_pos cert.hκ 5; linarith, by nlinarith [cert.hν, cert.hΩ]⟩
  · simp only [Nat.cast_zero, zero_add]
    exact mul_pos (mul_pos cert.hh cert.hω_n) (by norm_num)
  · norm_num
  · have h_vev_pos : 0 < Real.sqrt (-cert.μ_higgs_sq / cert.lam_higgs) :=
      Real.sqrt_pos.mpr (div_pos (by linarith [cert.hμ_h]) cert.hlam_h)
    have h_sum_pos : 0 < cert.g_weak ^ 2 + cert.gp_hyper ^ 2 := by
      have := sq_pos_of_ne_zero (ne_of_gt cert.hg_w)
      have := sq_pos_of_ne_zero (ne_of_gt cert.hgp_h)
      linarith
    have h_sqrt_pos : 0 < Real.sqrt (cert.g_weak ^ 2 + cert.gp_hyper ^ 2) :=
      Real.sqrt_pos.mpr h_sum_pos
    refine ⟨h_vev_pos, ?_⟩
    field_simp [ne_of_gt h_sqrt_pos]
  · have h_fac :
        (Real.cos cert.θ₁₂_ckm * Real.cos cert.θ₁₃_ckm) ^ 2 +
        (Real.sin cert.θ₁₂_ckm * Real.cos cert.θ₁₃_ckm) ^ 2 =
        ((Real.cos cert.θ₁₂_ckm) ^ 2 + (Real.sin cert.θ₁₂_ckm) ^ 2) * (Real.cos cert.θ₁₃_ckm) ^ 2 := by ring
    rw [h_fac, Real.cos_sq_add_sin_sq, one_mul, Real.cos_sq_add_sin_sq]
  · exact ⟨by ring, div_pos (mul_pos (by linarith [Real.pi_pos]) cert.hE_nu) cert.hdm_nu⟩
  · have hβ0 : 0 < 11 - (2 / 3 : ℝ) * (cert.N_f_qcd : ℝ) := by
      have : (cert.N_f_qcd : ℝ) ≤ 16 := Nat.cast_le.mpr cert.hNf_qcd
      linarith
    have hlog : 0 < Real.log (cert.Q_qcd / cert.Λ_qcd) :=
      Real.log_pos ((one_lt_div cert.hΛ_qcd).mpr cert.hQ_qcd)
    exact ⟨hβ0, div_pos (by linarith [Real.pi_pos]) (mul_pos hβ0 hlog)⟩
  · have hm_real : (3 : ℝ) ≤ (cert.m_cft : ℝ) := Nat.cast_le.mpr cert.hm_cft
    have h_prod_ge : (12 : ℝ) ≤ (cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1) := by nlinarith
    have h_div_le : 6 / ((cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hc_pos : 0 < 1 - 6 / ((cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1)) := by linarith
    have h_arg_pos : 0 < ((1 - 6 / ((cert.m_cft : ℝ) * ((cert.m_cft : ℝ) + 1))) * cert.Δ_cft) / 6 :=
      div_pos (mul_pos hc_pos cert.hΔ_cft) (by norm_num)
    exact ⟨by linarith, mul_pos (by linarith [Real.pi_pos]) (Real.sqrt_pos.mpr h_arg_pos)⟩
  · exact ⟨div_pos cert.hArea_rt (by linarith [cert.hGN_ads]),
           div_pos (by linarith [cert.hL_ads]) (by linarith [cert.hGN_ads])⟩
  · have hqec := cert.hd_qec
    omega
  · have hb_ne : cert.b_rg ≠ 0 := ne_of_gt cert.hb_rg
    constructor
    · field_simp [hb_ne]
      ring
    · exact mul_pos (one_div_pos.mpr cert.hyt_rg) (by linarith [cert.hη_rg])

end GeometricSingularityLoop.Milestone60

end
