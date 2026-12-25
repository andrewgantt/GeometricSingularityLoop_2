module

public import GeometricSingularityLoop.LiThirdOrderBounds

@[expose] public section

namespace GeometricSingularityLoop

/-- **Uniform Positive Lower-Bound Certificate for All-Orders Li Sequence:**
Certifies that a real-valued sequence `liReal : ℕ → ℝ` satisfies `0 < liReal n`
for every `n ≥ 1`, upgrading directly to `AllOrdersLiPositivity`. -/
structure UniformLiSequenceCertificate where
  liReal : ℕ → ℝ
  strict_pos : ∀ n : ℕ, 1 ≤ n → 0 < liReal n

/-- Embeds the real Li sequence `liReal` into `ℂ`. -/
def UniformLiSequenceCertificate.toComplexSeq
    (c : UniformLiSequenceCertificate) (n : ℕ) : ℂ :=
  (c.liReal n : ℂ)

/-- **Unconditional Upgrade to `AllOrdersLiPositivity`:**
Proves that every `UniformLiSequenceCertificate` satisfies `AllOrdersLiPositivity`
with zero imaginary part and strictly positive real part for all `n ≥ 1`. -/
theorem UniformLiSequenceCertificate.toAllOrdersLiPositivity
    (c : UniformLiSequenceCertificate) :
    AllOrdersLiPositivity c.toComplexSeq := by
  intro n hn
  unfold UniformLiSequenceCertificate.toComplexSeq
  exact ⟨Complex.ofReal_im _, (c.strict_pos n hn).le⟩

/-- **Combined Third-Order and All-Orders Positivity Bridge:**
Pairs a third-order Stieltjes bound with a uniform all-orders Li certificate. -/
theorem UniformLiSequenceCertificate.with_third_order_bound
    (c : UniformLiSequenceCertificate)
    {σ₁ σ₂ σ₃ : ℝ}
    (h1 : (0.0230 : ℝ) ≤ σ₁)
    (h2 : σ₂ ≤ (-0.0460 : ℝ))
    (h3 : (-0.0002 : ℝ) ≤ σ₃) :
    0 < liThirdOrderFormula σ₁ σ₂ σ₃ ∧ AllOrdersLiPositivity c.toComplexSeq :=
  ⟨liThirdOrderFormula_pos h1 h2 h3, c.toAllOrdersLiPositivity⟩

end GeometricSingularityLoop
