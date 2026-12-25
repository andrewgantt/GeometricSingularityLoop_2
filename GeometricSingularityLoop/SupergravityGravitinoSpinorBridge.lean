module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace GeometricSingularityLoop.SupergravitySpinorBridge

noncomputable section

def supercharges11D : ℕ := 32
def spinorDimM4 : ℕ := 4
def spinorDimK7 : ℕ := 8
def g2KillingSpinors : ℕ := 1

def susyNetVacuumEnergy (E_bos E_ferm : ℝ) : ℝ :=
  E_bos + E_ferm

theorem supercharge_factorization :
    spinorDimM4 * spinorDimK7 = supercharges11D := by
  rfl

theorem g2_preserves_N1_4D :
    spinorDimM4 * g2KillingSpinors = 4 ∧
    supercharges11D / spinorDimK7 = 4 := by
  constructor <;> rfl

theorem susy_vacuum_energy_vanishes {E_bos E_ferm : ℝ}
    (hbal : E_ferm = -E_bos) :
    susyNetVacuumEnergy E_bos E_ferm = 0 := by
  unfold susyNetVacuumEnergy
  rw [hbal]
  ring

end
end GeometricSingularityLoop.SupergravitySpinorBridge

end
