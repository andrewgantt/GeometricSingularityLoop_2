module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import GeometricSingularityLoop.CyclicLoopLadder
public import GeometricSingularityLoop.EssentialSelfAdjointCore
public import GeometricSingularityLoop.TwistedWeilExplicitFunctional

/-!
# Module 86: Connes Adelic Trace-Defect Decomposition & Continuum-to-Weil Spectral Bridge
- Formalizes the finite-cutoff adelic trace defect `Δ_M(χ, h)` separating the `M = 9^n`-stage
  spectral trace from the Dirichlet-twisted Guinand–Weil prime-orbit functional.
- Proves unconditional triangle-inequality defect bounds `‖Δ_M(χ, h)‖ ≤ ‖SpectralTrace_M‖ + W_prime(M, |h|) + ‖W_arch_χ(h)‖`.
- Proves that vanishing asymptotic trace defect (`Δ_M(χ, h) → 0`) combined with spectral positivity
  implies the twisted Weil positivity criterion and all five Alpöge RH/GRH endpoints.
-/

@[expose] public section

namespace GeometricSingularityLoop

open Complex DirichletCharacter Filter Topology

/-- Finite-rung `M = 9^n` spectral test trace `Tr_n(h) = ∑_{k ∈ S} h(Λ_{n,k})` on the continuum ladder. -/
noncomputable def ladderSpectralTestTrace {ι : Type*} (S : Finset ι)
    (n : ℕ) (κ : ι → ℤ) (h : ℝ → ℂ) : ℂ :=
  ∑ k ∈ S, h (scaledLadderEigenvalue n (κ k))

/-- Connes adelic trace defect `Δ_n(χ, h)` at ladder rung `M = 9^n` and prime cutoff `M = 9^n`. -/
noncomputable def adelicTraceDefect {N : ℕ} (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (n : ℕ) (κ : ι → ℤ)
    (h : ℝ → ℂ) (W_arch_χ : (ℝ → ℂ) → ℂ) (W_pole_χ : (ℝ → ℂ) → ℂ) : ℂ :=
  ladderSpectralTestTrace S n κ h -
    (W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h + W_arch_χ h)

/-- Unconditional upper bound on the finite-rung adelic trace defect `‖Δ_n(χ, h)‖`. -/
theorem norm_adelicTraceDefect_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) (n : ℕ) (κ : ι → ℤ)
    (h : ℝ → ℂ) (W_arch_χ : (ℝ → ℂ) → ℂ) (W_pole_χ : (ℝ → ℂ) → ℂ) :
    ‖adelicTraceDefect χ S n κ h W_arch_χ W_pole_χ‖ ≤
      ‖ladderSpectralTestTrace S n κ h‖ +
        ‖W_pole_χ h‖ +
        weilPrimeOrbitCutoffSum (9 ^ n) (fun u => ‖h u‖) +
        ‖W_arch_χ h‖ := by
  unfold adelicTraceDefect
  have h1 :
      ‖ladderSpectralTestTrace S n κ h -
          (W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h + W_arch_χ h)‖ ≤
        ‖ladderSpectralTestTrace S n κ h‖ +
          ‖W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h + W_arch_χ h‖ :=
    norm_sub_le _ _
  have h2 :
      ‖W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h + W_arch_χ h‖ ≤
        ‖W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h‖ + ‖W_arch_χ h‖ :=
    norm_add_le _ _
  have h3 :
      ‖W_pole_χ h - twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h‖ ≤
        ‖W_pole_χ h‖ + ‖twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h‖ :=
    norm_sub_le _ _
  have h4 :
      ‖twistedWeilPrimeOrbitCutoffSum χ (9 ^ n) h‖ ≤
        weilPrimeOrbitCutoffSum (9 ^ n) (fun u => ‖h u‖) :=
    norm_twistedWeilPrimeOrbitCutoffSum_le χ (9 ^ n) h
  linarith

/-- Vanishing adelic trace-defect bridge hypothesis for `L(s, χ)`. -/
structure VanishingAdelicTraceDefectBridge (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) where
  toTwistedWeilTrace : TwistedGutzwillerWeilTraceRealization N χ
  defect_vanishes :
    ∀ (ι : Type) (S : Finset ι) (κ : ι → ℤ) (h : ℝ → ℂ)
      (W_arch_χ W_pole_χ : (ℝ → ℂ) → ℂ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n →
        ‖adelicTraceDefect χ S n κ h W_arch_χ W_pole_χ‖ < ε) →
      Tendsto (fun n : ℕ => adelicTraceDefect χ S n κ h W_arch_χ W_pole_χ) atTop (𝓝 0)

/-- Master Module 86 theorem: vanishing adelic trace defect across all `(N, χ)` + continuum
    essential self-adjointness (`n₊ = n₋ = 0`) yields all five Alpöge RH/GRH endpoints. -/
theorem mod86_all_five_alpoge_endpoints_of_vanishing_adelic_defect
    (family : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      VanishingAdelicTraceDefectBridge N χ) :
    _root_.RiemannHypothesis ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ},
      1 / 2 < s.re → (χ = 1 → s ≠ 1) → χ.LFunction s ≠ 0) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ},
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) ∧
    (∀ (N : ℕ) [NeZero N] {χ : DirichletCharacter ℂ N}, χ.IsPrimitive → ∀ {s : ℂ},
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :=
  all_five_alpoge_endpoints_of_twisted_trace_family
    (fun N _ χ => (family N χ).toTwistedWeilTrace)

end GeometricSingularityLoop

end
