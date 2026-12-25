module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GeometricSingularityLoop.RiemannVonMangoldtCountingInversion

noncomputable section

open Real Complex MeasureTheory Filter Topology

public section

namespace GeometricSingularityLoop.AnalyticBridge

lemma log_add_two_le_three_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 2) ≤ 3 * ((x + 2) ^ ((1 : ℝ) / 3)) := by
  have hx2 : 0 < x + 2 := by linarith
  have hu : 0 < (x + 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx2 _
  have hlog_u : Real.log ((x + 2) ^ ((1 : ℝ) / 3)) ≤ (x + 2) ^ ((1 : ℝ) / 3) - 1 :=
    Real.log_le_sub_one_of_pos hu
  rw [Real.log_rpow hx2] at hlog_u
  linarith

structure LogarithmicRvmCountingBound (spectrum : ℕ → ℝ) where
  C_log : ℝ
  hC_pos : 0 < C_log
  log_counting_bound :
    ∀ n : ℕ, ((n + 2 : ℝ)) ≤ C_log * |spectrum n| * Real.log (|spectrum n| + 2)

noncomputable def LogarithmicRvmCountingBound.toPowerCountingBound
    {spectrum : ℕ → ℝ} (h : LogarithmicRvmCountingBound spectrum) :
    RiemannVonMangoldtCountingBound spectrum where
  C_rvm := 9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1
  hC_pos := by
    have hC : 0 < h.C_log := h.hC_pos
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  counting_bound n := by
    have hC : 0 < h.C_log := h.hC_pos
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h_abs_nonneg : 0 ≤ |spectrum n| := abs_nonneg (spectrum n)
    have h_cnt := h.log_counting_bound n
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h_log_bound : Real.log (|spectrum n| + 2) ≤ 3 * ((|spectrum n| + 2) ^ ((1 : ℝ) / 3)) :=
      log_add_two_le_three_rpow_one_third h_abs_nonneg
    have h_step1 : (n + 2 : ℝ) ≤ 3 * h.C_log * |spectrum n| * ((|spectrum n| + 2) ^ ((1 : ℝ) / 3)) := by
      have hmul : h.C_log * |spectrum n| * Real.log (|spectrum n| + 2) ≤
          h.C_log * |spectrum n| * (3 * ((|spectrum n| + 2) ^ ((1 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left h_log_bound (mul_nonneg (le_of_lt hC) h_abs_nonneg)
      linarith
    have h_big_pos : 0 ≤ 9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1 := by positivity
    by_cases h_small : |spectrum n| ≤ 1
    · have h_log_small : Real.log (|spectrum n| + 2) ≤ Real.log 3 :=
        Real.log_le_log (by linarith) (by linarith)
      have h_lower : 2 / (h.C_log * Real.log 3 + 1) ≤ |spectrum n| := by
        have hpos_d : 0 < h.C_log * Real.log 3 + 1 := by positivity
        rw [div_le_iff₀ hpos_d]
        have h1 : h.C_log * |spectrum n| * Real.log (|spectrum n| + 2) ≤
            h.C_log * |spectrum n| * Real.log 3 :=
          mul_le_mul_of_nonneg_left h_log_small (mul_nonneg (le_of_lt hC) h_abs_nonneg)
        linarith
      have h_lower_pos : 0 < 2 / (h.C_log * Real.log 3 + 1) := by positivity
      have h_rpow_small : (2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3) ≤
          |spectrum n| ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (le_of_lt h_lower_pos) h_lower (by norm_num)
      have hn_le : (n + 2 : ℝ) ≤ h.C_log * Real.log 3 := by
        have h1 : h.C_log * |spectrum n| * Real.log (|spectrum n| + 2) ≤
            h.C_log * 1 * Real.log 3 := by
          calc
            h.C_log * |spectrum n| * Real.log (|spectrum n| + 2)
                ≤ h.C_log * |spectrum n| * Real.log 3 :=
              mul_le_mul_of_nonneg_left h_log_small (mul_nonneg (le_of_lt hC) h_abs_nonneg)
            _ ≤ h.C_log * 1 * Real.log 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_small (le_of_lt hC)) hlog3
        linarith
      have h_u_pos : 0 < h.C_log * Real.log 3 + 1 := by positivity
      have h_base_gt : (1 : ℝ) ≤ ((2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3)) *
          ((h.C_log * Real.log 3 + 1) ^ 2) := by
        have h_pow_le : (h.C_log * Real.log 3 + 1) ^ ((4 : ℝ) / 3) ≤
            (h.C_log * Real.log 3 + 1) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_two] at h_pow_le
        have h_div_rpow : (2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3) =
            (2 : ℝ) ^ ((4 : ℝ) / 3) / (h.C_log * Real.log 3 + 1) ^ ((4 : ℝ) / 3) :=
          Real.div_rpow (by norm_num) (le_of_lt h_u_pos) ((4 : ℝ) / 3)
        rw [h_div_rpow]
        have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        have h_den_pos : 0 < (h.C_log * Real.log 3 + 1) ^ ((4 : ℝ) / 3) :=
          Real.rpow_pos_of_pos h_u_pos _
        rw [div_mul_eq_mul_div, le_div_iff₀ h_den_pos]
        nlinarith
      have h_log3_le_sq : h.C_log * Real.log 3 ≤ (h.C_log * Real.log 3 + 1) ^ 2 := by
        nlinarith [sq_nonneg (h.C_log * Real.log 3)]
      have h_u4_le : (h.C_log * Real.log 3 + 1) ^ 4 ≤
          9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1 := by linarith
      have h_rpow_low_nonneg : 0 ≤ (2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3) :=
        Real.rpow_nonneg (le_of_lt h_lower_pos) _
      calc
        (n + 2 : ℝ) ≤ h.C_log * Real.log 3 := hn_le
        _ ≤ (h.C_log * Real.log 3 + 1) ^ 2 := h_log3_le_sq
        _ = ((h.C_log * Real.log 3 + 1) ^ 2) * 1 := by ring
        _ ≤ ((h.C_log * Real.log 3 + 1) ^ 2) *
              (((2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3)) *
               ((h.C_log * Real.log 3 + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left h_base_gt (sq_nonneg _)
        _ = ((h.C_log * Real.log 3 + 1) ^ 4) *
              ((2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3)) := by ring
        _ ≤ (9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1) *
              ((2 / (h.C_log * Real.log 3 + 1)) ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right h_u4_le h_rpow_low_nonneg
        _ ≤ (9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1) *
              (|spectrum n| ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left h_rpow_small h_big_pos
    · push Not at h_small
      have h_plus2_le : |spectrum n| + 2 ≤ 3 * |spectrum n| := by linarith
      have h_rpow_le : (|spectrum n| + 2) ^ ((1 : ℝ) / 3) ≤ (3 * |spectrum n|) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) h_plus2_le (by norm_num)
      have h_three_le : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 := by
        calc
          (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have h_mul_rpow : (3 * |spectrum n|) ^ ((1 : ℝ) / 3) ≤ 3 * (|spectrum n| ^ ((1 : ℝ) / 3)) := by
        rw [Real.mul_rpow (by norm_num) h_abs_nonneg]
        nlinarith [Real.rpow_nonneg h_abs_nonneg ((1 : ℝ) / 3)]
      have h_prod : |spectrum n| * (|spectrum n| ^ ((1 : ℝ) / 3)) = |spectrum n| ^ ((4 : ℝ) / 3) := by
        calc
          |spectrum n| * (|spectrum n| ^ ((1 : ℝ) / 3))
              = (|spectrum n| ^ (1 : ℝ)) * (|spectrum n| ^ ((1 : ℝ) / 3)) := by rw [Real.rpow_one]
          _ = |spectrum n| ^ ((1 : ℝ) + (1 : ℝ) / 3) := by
              rw [← Real.rpow_add (by linarith)]
          _ = |spectrum n| ^ ((4 : ℝ) / 3) := by norm_num
      have h_rpow43_nonneg : 0 ≤ |spectrum n| ^ ((4 : ℝ) / 3) := Real.rpow_nonneg h_abs_nonneg _
      have h_chain : (n + 2 : ℝ) ≤ 9 * h.C_log * (|spectrum n| ^ ((4 : ℝ) / 3)) := by
        calc
          (n + 2 : ℝ)
              ≤ 3 * h.C_log * |spectrum n| * ((|spectrum n| + 2) ^ ((1 : ℝ) / 3)) := h_step1
          _ ≤ 3 * h.C_log * |spectrum n| * (3 * (|spectrum n| ^ ((1 : ℝ) / 3))) := by
              have : 0 ≤ 3 * h.C_log * |spectrum n| := by positivity
              exact mul_le_mul_of_nonneg_left (le_trans h_rpow_le h_mul_rpow) this
          _ = 9 * h.C_log * (|spectrum n| * (|spectrum n| ^ ((1 : ℝ) / 3))) := by ring
          _ = 9 * h.C_log * (|spectrum n| ^ ((4 : ℝ) / 3)) := by rw [h_prod]
      have h_coeff_le : 9 * h.C_log ≤
          9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1 := by
        have h4_nonneg : 0 ≤ (h.C_log * Real.log 3 + 1) ^ 4 := by positivity
        linarith
      calc
        (n + 2 : ℝ) ≤ (9 * h.C_log) * (|spectrum n| ^ ((4 : ℝ) / 3)) := h_chain
        _ ≤ (9 * h.C_log + (h.C_log * Real.log 3 + 1) ^ 4 + 1) *
              (|spectrum n| ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right h_coeff_le h_rpow43_nonneg

theorem riemannHypothesis_of_logarithmic_rvm_counting_bound
    (dist : AsymptoticWeilDistribution)
    (spectrum : ℕ → ℝ)
    (h_realized : ∀ n : ℕ, ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ ρ.im = spectrum n)
    (h_log_rvm : LogarithmicRvmCountingBound spectrum)
    (h_trace : ∀ f : ℝ → ℂ,
      realSpectrumTrace spectrum f = explicitArchimedeanTrace f - explicitPrimeOrbitTrace f)
    (h_encl : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∃ k : ℕ, s ∈ (dist.residue k).zeroSet.zeros)
    (h_iso : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      (∀ f : ℝ → ℂ,
        Filter.Tendsto
          (fun k : ℕ => finiteZeroSpectralSum f (dist.residue k).zeroSet.zeros)
          Filter.atTop
          (nhds (realSpectrumTrace spectrum f))) →
      ∃ n : ℕ, criticalStripToSpectral s = (spectrum n : ℂ)) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_rvm_counting_bound dist spectrum h_realized h_log_rvm.toPowerCountingBound h_trace h_encl h_iso

end GeometricSingularityLoop.AnalyticBridge

end
