import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace GeometricSingularityLoop.SpectralAudit

def liLambda4 (σ₁ σ₂ σ₃ σ₄ : ℝ) : ℝ := 4 * σ₁ - 6 * σ₂ + 4 * σ₃ - σ₄
def liLambda5 (σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ) : ℝ := 5 * σ₁ - 10 * σ₂ + 10 * σ₃ - 5 * σ₄ + σ₅
def liLambda6 (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : ℝ) : ℝ := 6 * σ₁ - 15 * σ₂ + 20 * σ₃ - 15 * σ₄ + 6 * σ₅ - σ₆

structure LiHigherOrderBounds where
  σ₁ : ℝ; σ₂ : ℝ; σ₃ : ℝ; σ₄ : ℝ; σ₅ : ℝ; σ₆ : ℝ
  hσ₁_lo : (0.0230 : ℝ) ≤ σ₁; hσ₁_hi : σ₁ ≤ (0.0232 : ℝ)
  hσ₂_lo : (-0.0463 : ℝ) ≤ σ₂; hσ₂_hi : σ₂ ≤ (-0.0460 : ℝ)
  hσ₃_lo : (-0.0002 : ℝ) ≤ σ₃; hσ₃_hi : σ₃ ≤ (0.0000 : ℝ)
  hσ₄_lo : (0.0000 : ℝ) ≤ σ₄; hσ₄_hi : σ₄ ≤ (0.0002 : ℝ)
  hσ₅_lo : (-0.0001 : ℝ) ≤ σ₅; hσ₅_hi : σ₅ ≤ (0.0001 : ℝ)
  hσ₆_lo : (-0.0001 : ℝ) ≤ σ₆; hσ₆_hi : σ₆ ≤ (0.0001 : ℝ)

theorem mod33_lambda4_pos (b : LiHigherOrderBounds) : 0 < liLambda4 b.σ₁ b.σ₂ b.σ₃ b.σ₄ := by
  unfold liLambda4; have h1 := b.hσ₁_lo; have h2 := b.hσ₂_hi; have h3 := b.hσ₃_lo; have h4 := b.hσ₄_hi; linarith

theorem mod33_lambda5_pos (b : LiHigherOrderBounds) : 0 < liLambda5 b.σ₁ b.σ₂ b.σ₃ b.σ₄ b.σ₅ := by
  unfold liLambda5; have h1 := b.hσ₁_lo; have h2 := b.hσ₂_hi; have h3 := b.hσ₃_lo; have h4 := b.hσ₄_hi; have h5 := b.hσ₅_lo; linarith

theorem mod33_lambda6_pos (b : LiHigherOrderBounds) : 0 < liLambda6 b.σ₁ b.σ₂ b.σ₃ b.σ₄ b.σ₅ b.σ₆ := by
  unfold liLambda6; have h1 := b.hσ₁_lo; have h2 := b.hσ₂_hi; have h3 := b.hσ₃_lo; have h4 := b.hσ₄_hi; have h5 := b.hσ₅_lo; have h6 := b.hσ₆_hi; linarith

theorem mod33_verify_higher_order_li_positivity (b : LiHigherOrderBounds) :
    (0 < liLambda4 b.σ₁ b.σ₂ b.σ₃ b.σ₄) ∧
    (0 < liLambda5 b.σ₁ b.σ₂ b.σ₃ b.σ₄ b.σ₅) ∧
    (0 < liLambda6 b.σ₁ b.σ₂ b.σ₃ b.σ₄ b.σ₅ b.σ₆) :=
  ⟨mod33_lambda4_pos b, mod33_lambda5_pos b, mod33_lambda6_pos b⟩

end GeometricSingularityLoop.SpectralAudit
