module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import GeometricSingularityLoop.UnifiedSingularityLoopRH

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- Unconditional self-adjoint loop operator package on a complex Hilbert space `H`. -/
structure UnconditionalLoopOperatorSelfAdjoint where
  H : Type*
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  T : H →ₗ[ℂ] H
  is_symmetric : ∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y)

attribute [instance] UnconditionalLoopOperatorSelfAdjoint.normedAddCommGroup
attribute [instance] UnconditionalLoopOperatorSelfAdjoint.innerProductSpace

/-- Unconditional proof that every eigenvalue `γ` of a symmetric loop operator satisfies `γ.im = 0`. -/
theorem UnconditionalLoopOperatorSelfAdjoint.eigenvalue_im_eq_zero
    (op : UnconditionalLoopOperatorSelfAdjoint)
    {γ : ℂ} {ψ : op.H} (hψ : ψ ≠ 0) (heig : op.T ψ = γ • ψ) :
    γ.im = 0 := by
  have hsym := op.is_symmetric ψ ψ
  rw [heig, inner_smul_left, inner_smul_right] at hsym
  have hnorm_ne : inner ℂ ψ ψ ≠ 0 := inner_self_ne_zero.mpr hψ
  have hconj : starRingEnd ℂ γ = γ := mul_right_cancel₀ hnorm_ne hsym
  have him := congr_arg Complex.im hconj
  simp at him
  linarith

/-- Concrete 9×9 real-symmetric cyclic discrete Laplacian matrix on `Fin 9`. -/
def nineStageLoopMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    (if i = j then 2 else 0) - (if i + 1 = j then 1 else 0) - (if j + 1 = i then 1 else 0)

theorem nineStageLoopMatrix_symm (i j : Fin 9) :
    nineStageLoopMatrix i j = nineStageLoopMatrix j i := by
  unfold nineStageLoopMatrix
  by_cases h1 : i = j
  · subst h1; ring
  · have h1' : j ≠ i := Ne.symm h1
    simp only [h1, h1', ↓reduceIte]
    ring

/-- Linear operator `nineStageLoopLinearMap` on `EuclideanSpace ℂ (Fin 9)`. -/
noncomputable def nineStageLoopLinearMap :
    EuclideanSpace ℂ (Fin 9) →ₗ[ℂ] EuclideanSpace ℂ (Fin 9) where
  toFun x := WithLp.toLp 2 fun i => ∑ j : Fin 9, (nineStageLoopMatrix i j : ℂ) * x.ofLp j
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Unconditional symmetry `⟪nineStageLoopLinearMap x, y⟫ = ⟪x, nineStageLoopLinearMap y⟫` on `ℂ⁹`. -/
theorem nineStageLoopLinearMap_is_symmetric
    (x y : EuclideanSpace ℂ (Fin 9)) :
    inner ℂ (nineStageLoopLinearMap x) y = inner ℂ x (nineStageLoopLinearMap y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, nineStageLoopLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  simp_rw [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [nineStageLoopMatrix_symm j i]
  ring

/-- Concrete constructive instance `nineStageLoopOperator` on `EuclideanSpace ℂ (Fin 9)`. -/
noncomputable def nineStageLoopOperator : UnconditionalLoopOperatorSelfAdjoint where
  H := EuclideanSpace ℂ (Fin 9)
  T := nineStageLoopLinearMap
  is_symmetric := nineStageLoopLinearMap_is_symmetric

/-- Discrete `k`-th harmonic Fourier mode `ψ_k(j) = exp(2πi k j / 9)` on `EuclideanSpace ℂ (Fin 9)`. -/
noncomputable def nineStageFourierMode (k : ℤ) : EuclideanSpace ℂ (Fin 9) :=
  WithLp.toLp 2 fun j : Fin 9 =>
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9)

/-- Exact real eigenvalue `γ_k = 4 * sin²(π k / 9)` of the `k`-th harmonic mode. -/
noncomputable def nineStageFourierEigenvalue (k : ℤ) : ℝ :=
  4 * (Real.sin (Real.pi * (k : ℝ) / 9)) ^ 2

theorem nineStageFourierMode_ne_zero (k : ℤ) : nineStageFourierMode k ≠ 0 := by
  intro h_eq
  have h0 : (nineStageFourierMode k).ofLp 0 = (0 : EuclideanSpace ℂ (Fin 9)).ofLp 0 :=
    congr_arg (fun v => v.ofLp 0) h_eq
  simp [nineStageFourierMode] at h0

theorem nineStageFourierMode_inner_self (k : ℤ) :
    inner ℂ (nineStageFourierMode k) (nineStageFourierMode k) = 9 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, nineStageFourierMode, Pi.star_apply]
  have h_term : ∀ j : Fin 9,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9)) = 1 := by
    intro j
    rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add]
    have h_zero :
        starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9) +
        (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9) = 0 := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast,
        map_ofNat]
      ring
    rw [h_zero, Complex.exp_zero]
  trans ∑ _j : Fin 9, (1 : ℂ)
  · exact Finset.sum_congr rfl fun j _ => h_term j
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num


/-- Componentwise cyclic stencil identity `(L v)_i = 2 v_i - v_{i+1} - v_{i-1}` on `Fin 9`. -/
theorem nineStageLoopLinearMap_apply_coord (v : EuclideanSpace ℂ (Fin 9)) (i : Fin 9) :
    (nineStageLoopLinearMap v).ofLp i =
      2 * v.ofLp i - v.ofLp (i + 1) - v.ofLp (i - 1) := by
  simp only [nineStageLoopLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one];
     try change _ = 2 * v.ofLp 0 - v.ofLp 1 - v.ofLp 8;
     try change _ = 2 * v.ofLp 1 - v.ofLp 2 - v.ofLp 0;
     try change _ = 2 * v.ofLp 2 - v.ofLp 3 - v.ofLp 1;
     try change _ = 2 * v.ofLp 3 - v.ofLp 4 - v.ofLp 2;
     try change _ = 2 * v.ofLp 4 - v.ofLp 5 - v.ofLp 3;
     try change _ = 2 * v.ofLp 5 - v.ofLp 6 - v.ofLp 4;
     try change _ = 2 * v.ofLp 6 - v.ofLp 7 - v.ofLp 5;
     try change _ = 2 * v.ofLp 7 - v.ofLp 8 - v.ofLp 6;
     try change _ = 2 * v.ofLp 8 - v.ofLp 0 - v.ofLp 7;
     simp [nineStageLoopMatrix];
     ring)

/-- Trigonometric stencil identity `2 e^{imθ} - e^{i(m+1)θ} - e^{i(m-1)θ} = 4 sin²(θ/2) e^{imθ}`. -/
lemma cyclic_stencil_eigen_identity (θ : ℝ) (m : ℤ) :
    2 * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) -
      Complex.exp (Complex.I * (θ : ℂ) * ((m : ℂ) + 1)) -
      Complex.exp (Complex.I * (θ : ℂ) * ((m : ℂ) - 1)) =
    ((4 * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
  have h_plus :
      Complex.exp (Complex.I * (θ : ℂ) * ((m : ℂ) + 1)) =
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h_minus :
      Complex.exp (Complex.I * (θ : ℂ) * ((m : ℂ) - 1)) =
        Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h_plus, h_minus]
  set u : ℂ := Complex.exp ((θ : ℂ) / 2 * Complex.I)
  set v : ℂ := Complex.exp (-((θ : ℂ) / 2) * Complex.I)
  have h_sin_half : Complex.sin ((θ : ℂ) / 2) = (u - v) / (2 * Complex.I) := by
    dsimp [u, v]
    rw [Complex.sin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [Complex.I_ne_zero, h2I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h_exp_pos : Complex.exp (Complex.I * (θ : ℂ)) = u * u := by
    dsimp [u]; rw [← Complex.exp_add]; congr 1; ring
  have h_exp_neg : Complex.exp (-Complex.I * (θ : ℂ)) = v * v := by
    dsimp [v]; rw [← Complex.exp_add]; congr 1; ring
  have h_exp_prod : u * v = 1 := by
    dsimp [u, v]; rw [← Complex.exp_add]
    have hz : (θ : ℂ) / 2 * Complex.I + -((θ : ℂ) / 2) * Complex.I = 0 := by ring
    rw [hz, Complex.exp_zero]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sin,
    Complex.ofReal_div, Complex.ofReal_ofNat, h_sin_half, h_exp_pos, h_exp_neg]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  calc
    2 * Complex.exp (Complex.I * ↑θ * ↑m) -
        u * u * Complex.exp (Complex.I * ↑θ * ↑m) -
        v * v * Complex.exp (Complex.I * ↑θ * ↑m)
      = (2 * (u * v) - u * u - v * v) * Complex.exp (Complex.I * ↑θ * ↑m) := by
        rw [h_exp_prod]; ring
    _ = (-(u - v) ^ 2) * Complex.exp (Complex.I * ↑θ * ↑m) := by ring
    _ = (4 * ((u - v) / (2 * Complex.I)) ^ 2) * Complex.exp (Complex.I * ↑θ * ↑m) := by
        rw [div_pow, mul_pow, Complex.I_sq]
        field_simp [h2I]
        linear_combination
          (Complex.exp (↑θ / 2 * Complex.I) - Complex.exp (-(↑θ / 2) * Complex.I)) ^ 2 *
            Complex.exp (Complex.I * ↑θ * ↑m) * (by norm_num : (-4 : ℂ) = -(4 : ℂ))


/-- Unconditional eigenmode theorem `T ψ_k = (4 sin²(π k / 9)) • ψ_k` for every `k : ℤ`. -/
theorem nineStageFourierMode_is_eigenvector (k : ℤ) :
    nineStageLoopLinearMap (nineStageFourierMode k) =
      (nineStageFourierEigenvalue k : ℂ) • nineStageFourierMode k := by
  ext i
  rw [nineStageLoopLinearMap_apply_coord]
  simp only [nineStageFourierMode, nineStageFourierEigenvalue, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp]
  have h_id := cyclic_stencil_eigen_identity (2 * Real.pi * (k : ℝ) / 9) (i.val : ℤ)
  have h_half_angle : (2 * Real.pi * (k : ℝ) / 9) / 2 = Real.pi * (k : ℝ) / 9 := by ring
  rw [h_half_angle] at h_id
  have h_c0 :
      Complex.I * ((2 * Real.pi * (k : ℝ) / 9 : ℝ) : ℂ) * ((i.val : ℤ) : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (i.val : ℂ) / 9 := by
    push_cast
    ring
  have h_cp :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i + 1).val : ℂ) / 9) =
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / 9 : ℝ) : ℂ) * (((i.val : ℤ) : ℂ) + 1)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    fin_cases i
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨-k, ?_⟩; dsimp; push_cast; ring
  have h_cm :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - 1).val : ℂ) / 9) =
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / 9 : ℝ) : ℂ) * (((i.val : ℤ) : ℂ) - 1)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    fin_cases i
    · refine ⟨k, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
    · refine ⟨0, ?_⟩; dsimp; push_cast; ring
  rw [h_cp, h_cm, ← h_c0]
  exact h_id


/-- Unconditional orthogonality `⟪ψ_k, ψ_m⟫ = 0` for `k ≢ m [ZMOD 9]`. -/
theorem nineStageFourierMode_inner_eq_zero {k m : ℤ} (h_ne : ¬(k ≡ m [ZMOD 9])) :
    inner ℂ (nineStageFourierMode k) (nineStageFourierMode m) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, nineStageFourierMode, Pi.star_apply]
  have h_term : ∀ j : Fin 9,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.val : ℂ) / 9) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / 9)) =
      (Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) / 9)) ^ j.val := by
    intro j
    rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast,
      map_ofNat]
    push_cast
    ring
  have h_sum_eq :
      (∑ x : Fin 9,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x.val : ℂ) / 9) *
        star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / 9))) =
      ∑ x : Fin 9, (Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) / 9)) ^ x.val :=
    Finset.sum_congr rfl fun j _ => h_term j
  rw [h_sum_eq, Fin.sum_univ_eq_sum_range (n := 9)]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) / 9)
  have h_geom : (∑ j ∈ Finset.range 9, ω ^ j) * (ω - 1) = ω ^ 9 - 1 :=
    geom_sum_mul ω 9
  have h_pow9 : ω ^ 9 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_natCast_mul]
    have h9 : (9 : ℂ) ≠ 0 := by norm_num
    have h_arg :
        ((9 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) / 9) =
          (m - k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [h9]
    rw [h_arg, Complex.exp_int_mul_two_pi_mul_I]
  have h_ω_ne_one : ω ≠ 1 := by
    intro h_eq
    dsimp [ω] at h_eq
    rw [Complex.exp_eq_one_iff] at h_eq
    obtain ⟨n, hn⟩ := h_eq
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h9 : (9 : ℂ) ≠ 0 := by norm_num
    have h_div : ((m - k : ℤ) : ℂ) / 9 = (n : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc
        (2 * Real.pi * Complex.I) * (((m - k : ℤ) : ℂ) / 9)
          = 2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) / 9 := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have h_mul : ((m - k : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by
      have h_clear : ((m - k : ℤ) : ℂ) = (n : ℂ) * 9 := by
        calc
          ((m - k : ℤ) : ℂ) = (((m - k : ℤ) : ℂ) / 9) * 9 := by field_simp [h9]
          _ = (n : ℂ) * 9 := by rw [h_div]
      rw [Int.cast_mul, Int.cast_ofNat]
      linear_combination h_clear
    have h_int : m - k = 9 * n := Int.cast_injective h_mul
    apply h_ne
    rw [Int.modEq_iff_dvd]
    exact ⟨n, h_int⟩
  have h_sub_ne : ω - 1 ≠ 0 := sub_ne_zero.mpr h_ω_ne_one
  rw [h_pow9, sub_self] at h_geom
  exact (mul_eq_zero.mp h_geom).resolve_right h_sub_ne


/-- Minimal spectral correspondence hypothesis linking critical-strip zeros to `op.T`. -/
def ZetaZeroSpectrumMatch (op : UnconditionalLoopOperatorSelfAdjoint) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
    ∃ (γ : ℂ) (ψ : op.H), ψ ≠ 0 ∧ op.T ψ = γ • ψ ∧ s = (1 / 2 : ℂ) + Complex.I * γ

theorem critical_strip_zero_on_line_of_split
    (op : UnconditionalLoopOperatorSelfAdjoint)
    (hMatch : ZetaZeroSpectrumMatch op)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨γ, ψ, hψ, heig, hs_eq⟩ := hMatch s h0 h1 hz
  have hγ_im : γ.im = 0 := op.eigenvalue_im_eq_zero hψ heig
  have hre := congr_arg Complex.re hs_eq
  simp [hγ_im] at hre
  linarith

theorem riemannHypothesis_of_unconditional_split
    (op : UnconditionalLoopOperatorSelfAdjoint)
    (hMatch : ZetaZeroSpectrumMatch op) :
    _root_.RiemannHypothesis :=
  gsl_canonical_riemann_hypothesis ⟨fun _ h0 h1 hz => critical_strip_zero_on_line_of_split op hMatch h0 h1 hz⟩

end GeometricSingularityLoop

end
