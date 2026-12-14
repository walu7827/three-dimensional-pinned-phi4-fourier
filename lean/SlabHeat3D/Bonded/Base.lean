import SlabHeat3D.Slab

/-! # Slab and column models with variable normal bond strengths

Used for the long-column comparison in the proof of Lemma st-symbol
("cut the two groups of bonds just outside the slab and lower their
strength continuously from one to zero"). The normal bond between
layers `j` and `j+1` has strength `w j ∈ [0,1]`; all other terms of the
Hamiltonian are unchanged. The files in `SlabHeat3D/Bonded/` repeat the
model-specific part of the Gibbs and gradient-diffusion theory for this
family, with the original statements and proofs.
-/

namespace SlabHeat3D.Bonded

class BondWeights (n : ℕ) where
  w : Fin n → ℝ
  nonneg : ∀ j,0 ≤ w j
  le_one : ∀ j,w j ≤ 1

def bondW {n : ℕ} [BondWeights n] (j : Fin n) : ℝ := BondWeights.w j

theorem bondW_nonneg {n : ℕ} [BondWeights n] (j : Fin n) : 0 ≤ bondW j := BondWeights.nonneg j
theorem bondW_le_one {n : ℕ} [BondWeights n] (j : Fin n) : bondW j ≤ 1 := BondWeights.le_one j

/-- All normal bonds at full strength: the original model. -/
@[reducible] def fullBonds (n : ℕ) : BondWeights n := ⟨fun _ => 1,fun _ => zero_le_one,fun _ => le_rfl⟩

end SlabHeat3D.Bonded
