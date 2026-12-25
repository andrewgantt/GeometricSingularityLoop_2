module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import GeometricSingularityLoop.ExplicitWeilMaster

@[expose] public section

/-!
# Explicit Prime-Orbit & Chebyshev $\psi(x)$ Bridge

Connects the Guinand–Weil prime-orbit functional in `ExplicitWeilMaster`
directly to Mathlib's `ArithmeticFunction.vonMangoldt` ($\Lambda(n)$) and
Chebyshev's second function `Chebyshev.psi` ($\psi(x) = \sum_{n \le x} \Lambda(n)$),
proving unconditional symmetry, nonnegativity, step-difference, and Abel
summation-by-parts identities with zero custom axioms.
-/

namespace GeometricSingularityLoop

open ArithmeticFunction Chebyshev

/-- **Truncated Guinand–Weil Prime-Orbit Sum (`W_prime^{(N)}(f)`):**
Evaluates the prime-power trace over `n ∈ Finset.Icc 1 N` weighted by
`Λ(n) / √n` against the logarithmic test pair `f (Real.log n) + f (-Real.log n)`. -/
noncomputable def vonMangoldtPrimeOrbitSum (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
      (f (Real.log (n : ℝ)) + f (-Real.log (n : ℝ)))

/-- **Real-Valued Truncated Prime-Orbit Sum:** -/
noncomputable def vonMangoldtRealPrimeOrbitSum (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (Λ n / Real.sqrt (n : ℝ)) *
      (g (Real.log (n : ℝ)) + g (-Real.log (n : ℝ)))

/-- **Even-Test Reflection Identity (`f (-u) = f u → W_prime^{(N)}(f) = 2 ∑ (Λ(n)/√n) f(log n)`):** -/
theorem vonMangoldtPrimeOrbitSum_of_even
    (N : ℕ) {f : ℝ → ℂ} (heven : ∀ u : ℝ, f (-u) = f u) :
    vonMangoldtPrimeOrbitSum N f =
      2 * ∑ n ∈ Finset.Icc 1 N,
        (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) * f (Real.log (n : ℝ)) := by
  unfold vonMangoldtPrimeOrbitSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [heven (Real.log (n : ℝ))]
  ring

/-- **Unconditional Nonnegativity for Nonnegative Real Test Functions:** -/
theorem vonMangoldtRealPrimeOrbitSum_nonneg
    (N : ℕ) {g : ℝ → ℝ} (hg : ∀ u : ℝ, 0 ≤ g u) :
    0 ≤ vonMangoldtRealPrimeOrbitSum N g := by
  unfold vonMangoldtRealPrimeOrbitSum
  refine Finset.sum_nonneg fun n _ => ?_
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg hΛ hsqrt
  have hg_sum : 0 ≤ g (Real.log (n : ℝ)) + g (-Real.log (n : ℝ)) :=
    add_nonneg (hg _) (hg _)
  exact mul_nonneg hw hg_sum

/-- **Chebyshev $\psi$ Step-Difference Identity (`ψ(n + 1) - ψ(n) = Λ(n + 1)`):** -/
theorem chebyshev_psi_nat_succ_sub (n : ℕ) :
    psi ((n + 1 : ℕ) : ℝ) - psi (n : ℝ) = Λ (n + 1) := by
  rw [Chebyshev.psi_eq_sum_Icc ((n + 1 : ℕ) : ℝ), Chebyshev.psi_eq_sum_Icc (n : ℝ)]
  simp only [Nat.floor_natCast]
  have hIcc : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 0 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  ring

/-- **Discrete Abel Summation-by-Parts Identity for $\Lambda(n)$ and Chebyshev $\psi(n)$:**
Relates any weighted von Mangoldt sum `∑ n ∈ Icc 1 N, Λ n * g n` directly to
Chebyshev's `psi` function via discrete summation by parts. -/
theorem vonMangoldt_abel_summation
    (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * g n =
      psi (N : ℝ) * g N -
        ∑ n ∈ Finset.Icc 1 (N - 1), psi (n : ℝ) * (g (n + 1) - g n) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  induction M with
  | zero =>
    simp [Chebyshev.psi_one]
  | succ m ih =>
    have hIcc_succ : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hIcc_sub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_sub : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih
    rw [hIcc_succ, Finset.sum_insert hnotmem, ih]
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub, hIcc_sub, Finset.sum_insert hnotmem_sub]
    have hstep := chebyshev_psi_nat_succ_sub (m + 1)
    have hcast1 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : (m + 1 + 1 : ℕ) = m + 2 := by omega
    rw [hcast1, hcast2] at hstep
    rw [Nat.succ_eq_add_one, hcast1]
    rw [← hstep]
    ring

/-- **Chebyshev Upper Envelope on Prime-Orbit Weights (`ψ(N) ≤ π(N) * log N`):** -/
theorem chebyshev_psi_le_primeCounting_mul_log (N : ℕ) :
    psi (N : ℝ) ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) :=
  Chebyshev.psi_le_primeCounting_mul_log N


/-- **Infinite Guinand–Weil Prime-Orbit Trace (`∑' n, (Λ(n+1)/√(n+1)) (f(log(n+1)) + f(-log(n+1)))`):** -/
noncomputable def tsumVonMangoldtPrimeOrbit (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ,
    (((Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
      (f (Real.log ((n + 1 : ℕ) : ℝ)) + f (-Real.log ((n + 1 : ℕ) : ℝ)))

/-- **Unconditional Convergence of Dirichlet von Mangoldt Series for `σ > 1`:**
Proves via `ArithmeticFunction.vonMangoldt_le_log` and `Real.log_le_rpow_div`
that `∑' n : ℕ, Λ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ σ` converges unconditionally
for every real `σ > 1`. -/
theorem summable_vonMangoldt_div_rpow
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ σ) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hσ)
  have hp : 1 < 1 + ε := by linarith
  have h_pseries : Summable (fun k : ℕ => ((k : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have h_shift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
    h_pseries.comp_injective (fun a b h => by omega)
  have h_dom : Summable (fun n : ℕ => (1 / ε) * (((n + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
    h_shift.mul_left (1 / ε)
  refine Summable.of_nonneg_of_le
    (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (by positivity) _))
    (fun n => ?_) h_dom
  set x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by unfold x; positivity
  have hx_ge1 : 1 ≤ x := by
    unfold x
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hΛ_le : Λ (n + 1) ≤ Real.log x :=
    ArithmeticFunction.vonMangoldt_le_log
  have hlog_le : Real.log x ≤ x ^ ε / ε :=
    Real.log_le_rpow_div hx_pos.le hε
  have hnum : Λ (n + 1) ≤ x ^ ε / ε := le_trans hΛ_le hlog_le
  have hpow_pos : 0 < x ^ σ := Real.rpow_pos_of_pos hx_pos σ
  have hpow_split : x ^ σ = x ^ ε * x ^ (1 + ε) := by
    rw [← Real.rpow_add hx_pos]
    congr 1
    unfold ε
    ring
  calc Λ (n + 1) / x ^ σ
      ≤ (x ^ ε / ε) / x ^ σ := div_le_div_of_nonneg_right hnum hpow_pos.le
    _ = (x ^ ε / ε) / (x ^ ε * x ^ (1 + ε)) := by rw [hpow_split]
    _ = (1 / ε) * (x ^ (1 + ε))⁻¹ := by
        have hxe_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx_pos ε).ne'
        have hx1e_ne : x ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hx_pos (1 + ε)).ne'
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp [hxe_ne, hx1e_ne, hε_ne]

/-- **Unconditional Convergence of GTOM Prime-Orbit Trace for Exponentially Decaying Tests (`δ > 1/2`):**
Proves with zero external hypotheses that whenever a test function `f : ℝ → ℂ`
satisfies `‖f u‖ ≤ C * Real.exp (-δ * |u|)` for some `δ > 1/2` and `C ≥ 0`,
the full infinite Guinand–Weil prime-orbit series `tsumVonMangoldtPrimeOrbit f`
converges unconditionally (`Summable`). -/
theorem summable_vonMangoldt_primeOrbit_of_exp_decay
    {f : ℝ → ℂ} {C δ : ℝ} (hδ : 1 / 2 < δ)
    (hf : ∀ u : ℝ, ‖f u‖ ≤ C * Real.exp (-δ * |u|)) :
    Summable (fun n : ℕ =>
      (((Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        (f (Real.log ((n + 1 : ℕ) : ℝ)) + f (-Real.log ((n + 1 : ℕ) : ℝ)))) := by
  have hσ : 1 < δ + 1 / 2 := by linarith
  have h_dom : Summable (fun n : ℕ => (2 * C) * (Λ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (δ + 1 / 2))) :=
    (summable_vonMangoldt_div_rpow hσ).mul_left (2 * C)
  refine Summable.of_norm_bounded h_dom fun n => ?_
  set x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by unfold x; positivity
  have hx_ge1 : 1 ≤ x := by
    unfold x
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hw_nonneg : 0 ≤ Λ (n + 1) / Real.sqrt x :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg x)
  have hf_pos : ‖f (Real.log x)‖ ≤ C * x ^ (-δ) := by
    calc ‖f (Real.log x)‖
        ≤ C * Real.exp (-δ * |Real.log x|) := hf (Real.log x)
      _ = C * Real.exp (Real.log x * (-δ)) := by
          rw [abs_of_nonneg hlog_nonneg]; ring_nf
      _ = C * x ^ (-δ) := by
          rw [← Real.rpow_def_of_pos hx_pos (-δ)]
  have hf_neg : ‖f (-Real.log x)‖ ≤ C * x ^ (-δ) := by
    calc ‖f (-Real.log x)‖
        ≤ C * Real.exp (-δ * |-Real.log x|) := hf (-Real.log x)
      _ = C * Real.exp (Real.log x * (-δ)) := by
          rw [abs_neg, abs_of_nonneg hlog_nonneg]; ring_nf
      _ = C * x ^ (-δ) := by
          rw [← Real.rpow_def_of_pos hx_pos (-δ)]
  have hpair_norm : ‖f (Real.log x) + f (-Real.log x)‖ ≤ 2 * C * x ^ (-δ) := by
    calc ‖f (Real.log x) + f (-Real.log x)‖
        ≤ ‖f (Real.log x)‖ + ‖f (-Real.log x)‖ := norm_add_le _ _
      _ ≤ C * x ^ (-δ) + C * x ^ (-δ) := add_le_add hf_pos hf_neg
      _ = 2 * C * x ^ (-δ) := by ring
  have hpow_rel : x ^ (-δ) / Real.sqrt x = (x ^ (δ + 1 / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]
    congr 1
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg]
  calc (Λ (n + 1) / Real.sqrt x) * ‖f (Real.log x) + f (-Real.log x)‖
      ≤ (Λ (n + 1) / Real.sqrt x) * (2 * C * x ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hpair_norm hw_nonneg
    _ = (2 * C) * (Λ (n + 1) * (x ^ (-δ) / Real.sqrt x)) := by ring
    _ = (2 * C) * (Λ (n + 1) / x ^ (δ + 1 / 2)) := by
        rw [hpow_rel, ← div_eq_mul_inv]


/-- **Non-Prime-Power Vanishing of GTOM Prime-Orbit Terms:**
Proves unconditionally from `ArithmeticFunction.vonMangoldt_eq_zero_iff` that
every integer `n` that is not a prime power (`¬ IsPrimePow n`) contributes
strictly `0` to the Guinand–Weil prime-orbit functional. -/
theorem vonMangoldt_primeOrbit_term_eq_zero_of_not_isPrimePow
    {n : ℕ} (hn : ¬ IsPrimePow n) (f : ℝ → ℂ) :
    (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
      (f (Real.log (n : ℝ)) + f (-Real.log (n : ℝ))) = 0 := by
  have hΛ : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
  simp [hΛ]

/-- **Exact Prime-Power Orbit Weight (`Λ(p^k) / √(p^k) = log p / p^(k/2)`):** -/
theorem vonMangoldt_prime_pow_div_sqrt
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ) =
      Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) := by
  have hk0 : k ≠ 0 := by omega
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hp]
  congr 1
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) k,
    ← Real.rpow_mul hp_nonneg]
  congr 1
  ring

/-- **Exact Prime-Power Guinand–Weil Orbit Term (`(log p / p^(k/2)) * (f(k log p) + f(-k log p))`):** -/
theorem vonMangoldt_prime_pow_orbit_term
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (f : ℝ → ℂ) :
    (((Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ) : ℝ) : ℂ)) *
      (f (Real.log ((p ^ k : ℕ) : ℝ)) + f (-Real.log ((p ^ k : ℕ) : ℝ))) =
      (((Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) *
        (f ((k : ℝ) * Real.log (p : ℝ)) + f (-((k : ℝ) * Real.log (p : ℝ)))) := by
  rw [vonMangoldt_prime_pow_div_sqrt hp hk]
  have hlog : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog]

/-- **Prime-Power Filter Identity for Truncated GTOM Prime-Orbit Sums:** -/
theorem vonMangoldtPrimeOrbitSum_eq_sum_filter_isPrimePow
    (N : ℕ) (f : ℝ → ℂ) :
    vonMangoldtPrimeOrbitSum N f =
      ∑ n ∈ (Finset.Icc 1 N).filter IsPrimePow,
        (((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
          (f (Real.log (n : ℝ)) + f (-Real.log (n : ℝ))) := by
  unfold vonMangoldtPrimeOrbitSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with hpp
  · rfl
  · exact vonMangoldt_primeOrbit_term_eq_zero_of_not_isPrimePow hpp f

end GeometricSingularityLoop

end
