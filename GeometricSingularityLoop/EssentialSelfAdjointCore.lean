module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Pointwise

/-!
# Continuum Essential Self-Adjointness Core (`T_∞` on `ℤ →₀ ℂ`) & Vanishing Deficiency Indices `(0, 0)`
-/

@[expose] public section

namespace GeometricSingularityLoop

open Complex

/-- Dense core of finitely supported Fourier sequences `c : ℤ →₀ ℂ` on the continuum circle `S¹`. -/
abbrev ContinuumFourierCore := ℤ →₀ ℂ

/-- Exact continuum Laplacian eigenvalue `λ_k = k²` for Fourier harmonic `k : ℤ`. -/
def continuumEigenvalue (k : ℤ) : ℝ :=
  (k : ℝ) ^ 2

theorem continuumEigenvalue_nonneg (k : ℤ) : 0 ≤ continuumEigenvalue k := by
  unfold continuumEigenvalue
  positivity

/-- Standard `ℓ²(ℤ)` inner product `⟪x, y⟫ = ∑_k x_k · conj(y_k)` on `ContinuumFourierCore`. -/
noncomputable def continuumCoreInner (x y : ContinuumFourierCore) : ℂ :=
  ∑ k ∈ x.support, x k * starRingEnd ℂ (y k)

/-- Unbounded continuum Laplacian `T_∞` acting on `ContinuumFourierCore` via `(T_∞ x)_k = k² x_k`. -/
noncomputable def continuumLaplacianCore : ContinuumFourierCore →ₗ[ℂ] ContinuumFourierCore where
  toFun x := x.sum fun k c => Finsupp.single k ((continuumEigenvalue k : ℂ) * c)
  map_add' x y := by
    rw [Finsupp.sum_add_index']
    · intro k; simp
    · intro k a b; simp [mul_add, Finsupp.single_add]
  map_smul' a x := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun k => by simp)]
    simp only [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun k c => ?_
    ext m
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring

theorem continuumLaplacianCore_apply (x : ContinuumFourierCore) (k : ℤ) :
    continuumLaplacianCore x k = (continuumEigenvalue k : ℂ) * x k := by
  change (∑ b ∈ x.support, Finsupp.single b ((continuumEigenvalue b : ℂ) * x b)) k = _
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hk
    simp [Finsupp.notMem_support_iff.mp hk]

/-- Essential symmetry `⟪T_∞ x, y⟫ = ⟪x, T_∞ y⟫` on the dense Fourier core `ℤ →₀ ℂ`. -/
theorem continuumLaplacianCore_is_symmetric (x y : ContinuumFourierCore) :
    continuumCoreInner (continuumLaplacianCore x) y =
      continuumCoreInner x (continuumLaplacianCore y) := by
  simp only [continuumCoreInner, continuumLaplacianCore_apply]
  have hx :
      (∑ k ∈ x.support, x k * starRingEnd ℂ ((continuumEigenvalue k : ℂ) * y k)) =
        ∑ k ∈ x.support ∪ y.support, x k * starRingEnd ℂ ((continuumEigenvalue k : ℂ) * y k) := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ?_
    simp [Finsupp.notMem_support_iff.mp hk]
  have h_sub : (continuumLaplacianCore x).support ⊆ x.support ∪ y.support := by
    intro k hk
    rw [Finsupp.mem_support_iff, continuumLaplacianCore_apply] at hk
    exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun h0 => hk (by simp [h0]))
  have htx :
      (∑ k ∈ (continuumLaplacianCore x).support,
        ((continuumEigenvalue k : ℂ) * x k) * starRingEnd ℂ (y k)) =
        ∑ k ∈ x.support ∪ y.support,
          ((continuumEigenvalue k : ℂ) * x k) * starRingEnd ℂ (y k) := by
    refine Finset.sum_subset h_sub fun k _ hk => ?_
    have h0 := Finsupp.notMem_support_iff.mp hk
    rw [continuumLaplacianCore_apply] at h0
    simp [h0]
  rw [htx, hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Right-inverse core operator `(T_∞ ± i I)⁻¹` acting by `(k² ± i)⁻¹` on `ContinuumFourierCore`. -/
noncomputable def continuumResolventCore (sign : ℝ) : ContinuumFourierCore →ₗ[ℂ] ContinuumFourierCore where
  toFun y := y.sum fun k c =>
    Finsupp.single k (((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I)⁻¹ * c)
  map_add' x y := by
    rw [Finsupp.sum_add_index']
    · intro k; simp
    · intro k a b; simp [mul_add, Finsupp.single_add]
  map_smul' a x := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun k => by simp)]
    simp only [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun k c => ?_
    ext m
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring

theorem continuumResolventCore_apply (sign : ℝ) (y : ContinuumFourierCore) (k : ℤ) :
    continuumResolventCore sign y k =
      ((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I)⁻¹ * y k := by
  change (∑ b ∈ y.support,
    Finsupp.single b (((continuumEigenvalue b : ℂ) + (sign : ℂ) * Complex.I)⁻¹ * y b)) k = _
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hk
    simp [Finsupp.notMem_support_iff.mp hk]

lemma continuum_shift_ne_zero (k : ℤ) {sign : ℝ} (hsign : sign ≠ 0) :
    (continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp at him
  exact hsign him

/-- Exact dense-range identity `(T_∞ + sign·i I)(R_{sign} y) = y` for every `sign ≠ 0`. -/
theorem continuumLaplacianCore_add_i_surjective
    (y : ContinuumFourierCore) {sign : ℝ} (hsign : sign ≠ 0) :
    ∃ x : ContinuumFourierCore,
      continuumLaplacianCore x + ((sign : ℂ) * Complex.I) • x = y := by
  refine ⟨continuumResolventCore sign y, ?_⟩
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    continuumLaplacianCore_apply, continuumResolventCore_apply]
  have hne : (continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I ≠ 0 :=
    continuum_shift_ne_zero k hsign
  calc
    (continuumEigenvalue k : ℂ) * (((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I)⁻¹ * y k) +
        (sign : ℂ) * Complex.I * (((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I)⁻¹ * y k)
      = (((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I) *
          ((continuumEigenvalue k : ℂ) + (sign : ℂ) * Complex.I)⁻¹) * y k := by ring
    _ = 1 * y k := by rw [mul_inv_cancel₀ hne]
    _ = y k := one_mul _

/-- Vanishing deficiency indices `(n₊, n₋) = (0, 0)` on `ContinuumFourierCore`. -/
theorem continuumGTOM_essentially_self_adjoint :
    (∀ x y : ContinuumFourierCore,
      continuumCoreInner (continuumLaplacianCore x) y =
        continuumCoreInner x (continuumLaplacianCore y)) ∧
    (∀ y : ContinuumFourierCore, ∃ x : ContinuumFourierCore,
      continuumLaplacianCore x + Complex.I • x = y) ∧
    (∀ y : ContinuumFourierCore, ∃ x : ContinuumFourierCore,
      continuumLaplacianCore x + (-Complex.I) • x = y) := by
  refine ⟨continuumLaplacianCore_is_symmetric, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := continuumLaplacianCore_add_i_surjective y (sign := 1) one_ne_zero
    refine ⟨x, ?_⟩
    simpa using hx
  · intro y
    obtain ⟨x, hx⟩ := continuumLaplacianCore_add_i_surjective y (sign := -1) (by norm_num)
    refine ⟨x, ?_⟩
    simpa using hx

end GeometricSingularityLoop

end
