module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic

/-!
# Continuum Loop Ladder (`M = 9^n`) & Spectral Continuum Limit (`γ_{n,k} · (9^n / 2π)² → k²`)
-/

@[expose] public section

namespace GeometricSingularityLoop

open Complex Filter Topology

/-- `M = 9^n`-stage cyclic discrete Laplacian matrix on `Fin (9 ^ n)`. -/
def ladderLoopMatrix (n : ℕ) : Matrix (Fin (9 ^ n)) (Fin (9 ^ n)) ℝ :=
  fun i j =>
    (if i = j then 2 else 0) - (if i + 1 = j then 1 else 0) - (if j + 1 = i then 1 else 0)

theorem ladderLoopMatrix_symm (n : ℕ) (i j : Fin (9 ^ n)) :
    ladderLoopMatrix n i j = ladderLoopMatrix n j i := by
  unfold ladderLoopMatrix
  by_cases h1 : i = j
  · subst h1; ring
  · have h1' : j ≠ i := Ne.symm h1
    simp only [h1, h1', ↓reduceIte]
    ring

/-- Linear operator `ladderLoopLinearMap n` on `EuclideanSpace ℂ (Fin (9 ^ n))`. -/
noncomputable def ladderLoopLinearMap (n : ℕ) :
    EuclideanSpace ℂ (Fin (9 ^ n)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (9 ^ n)) where
  toFun x := WithLp.toLp 2 fun i => ∑ j : Fin (9 ^ n), (ladderLoopMatrix n i j : ℂ) * x.ofLp j
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Symmetry `⟪ladderLoopLinearMap n x, y⟫ = ⟪x, ladderLoopLinearMap n y⟫` at every ladder rung `n`. -/
theorem ladderLoopLinearMap_is_symmetric (n : ℕ)
    (x y : EuclideanSpace ℂ (Fin (9 ^ n))) :
    inner ℂ (ladderLoopLinearMap n x) y = inner ℂ x (ladderLoopLinearMap n y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ladderLoopLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  simp_rw [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ladderLoopMatrix_symm n j i]
  ring

/-- Discrete `k`-th harmonic Fourier mode `ψ_{n,k}(j) = exp(2πi k j / 9^n)` on `ℂ^{9^n}`. -/
noncomputable def ladderFourierMode (n : ℕ) (k : ℤ) : EuclideanSpace ℂ (Fin (9 ^ n)) :=
  WithLp.toLp 2 fun j : Fin (9 ^ n) =>
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / ((9 ^ n : ℕ) : ℂ))

/-- Exact real eigenvalue `γ_{n,k} = 4 sin²(π k / 9^n)` at ladder rung `n`. -/
noncomputable def ladderFourierEigenvalue (n : ℕ) (k : ℤ) : ℝ :=
  4 * (Real.sin (Real.pi * (k : ℝ) / ((9 ^ n : ℕ) : ℝ))) ^ 2

/-- Rescaled continuum Laplacian eigenvalue `Λ_{n,k} = (9^n / 2π)² · γ_{n,k}`. -/
noncomputable def scaledLadderEigenvalue (n : ℕ) (k : ℤ) : ℝ :=
  (((9 ^ n : ℕ) : ℝ) / (2 * Real.pi)) ^ 2 * ladderFourierEigenvalue n k

theorem ladderFourierMode_inner_self (n : ℕ) (k : ℤ) :
    inner ℂ (ladderFourierMode n k) (ladderFourierMode n k) = ((9 ^ n : ℕ) : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ladderFourierMode, Pi.star_apply]
  have h_term : ∀ j : Fin (9 ^ n),
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / ((9 ^ n : ℕ) : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / ((9 ^ n : ℕ) : ℂ))) = 1 := by
    intro j
    rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add]
    have h_zero :
        starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / ((9 ^ n : ℕ) : ℂ)) +
        (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / ((9 ^ n : ℕ) : ℂ)) = 0 := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast,
        map_ofNat]
      ring
    rw [h_zero, Complex.exp_zero]
  trans ∑ _j : Fin (9 ^ n), (1 : ℂ)
  · exact Finset.sum_congr rfl fun j _ => h_term j
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- Continuum spectral limit `lim_{n → ∞} (9^n / 2π)² · 4 sin²(π k / 9^n) = k²` for every `k : ℤ`. -/
theorem tendsto_scaledFourierEigenvalue_continuum (k : ℤ) :
    Tendsto (fun n : ℕ => scaledLadderEigenvalue n k) atTop (𝓝 ((k : ℝ) ^ 2)) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : (fun n : ℕ => scaledLadderEigenvalue n 0) = fun _ => (0 : ℝ) := by
      ext n
      simp [scaledLadderEigenvalue, ladderFourierEigenvalue]
    rw [h0]
    simp
  · have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h_pow_nat : Tendsto (fun n : ℕ => (9 : ℕ) ^ n) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun n hn => le_trans hn (le_of_lt (Nat.lt_pow_self (by decide : 1 < 9)))⟩
    have h_pow_tendsto : Tendsto (fun n : ℕ => ((9 ^ n : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp h_pow_nat
    have h_inv_tendsto : Tendsto (fun n : ℕ => (((9 ^ n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h_pow_tendsto
    let u : ℕ → ℝ := fun n => Real.pi * (k : ℝ) / ((9 ^ n : ℕ) : ℝ)
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      have h_mul : Tendsto (fun n : ℕ => (Real.pi * (k : ℝ)) * (((9 ^ n : ℕ) : ℝ))⁻¹) atTop
          (𝓝 ((Real.pi * (k : ℝ)) * 0)) :=
        h_inv_tendsto.const_mul (Real.pi * (k : ℝ))
      simpa [u, div_eq_mul_inv] using h_mul
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
      intro n
      dsimp [u]
      exact div_ne_zero (mul_ne_zero hpi hk_real) (Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num)))
    have h_slope : Tendsto (fun t : ℝ => t⁻¹ * Real.sin t) (𝓝[≠] 0) (𝓝 1) := by
      have h_deriv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [slope, vsub_eq_sub, sub_zero, Real.sin_zero, smul_eq_mul] using h_deriv
    have hu_nhdsWithin : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Eventually.of_forall hu_ne⟩
    have h_sinc : Tendsto (fun n : ℕ => (u n)⁻¹ * Real.sin (u n)) atTop (𝓝 1) :=
      h_slope.comp hu_nhdsWithin
    have h_sq : Tendsto (fun n : ℕ => ((k : ℝ) * ((u n)⁻¹ * Real.sin (u n))) ^ 2) atTop
        (𝓝 (((k : ℝ) * 1) ^ 2)) :=
      (h_sinc.const_mul (k : ℝ)).pow 2
    have h_eq :
        (fun n : ℕ => ((k : ℝ) * ((u n)⁻¹ * Real.sin (u n))) ^ 2) =
          fun n : ℕ => scaledLadderEigenvalue n k := by
      ext n
      dsimp [scaledLadderEigenvalue, ladderFourierEigenvalue, u]
      have hM : ((9 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
      field_simp [hpi, hk_real, hM]
      ring
    rw [h_eq] at h_sq
    simpa using h_sq

end GeometricSingularityLoop

end
