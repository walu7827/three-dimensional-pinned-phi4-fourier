import SlabHeat3D.Slab
import SlabHeat3D.Bonded.Base
/-! The geometry and oriented inward heat in R1, before equation (1).
The parameter n counts normal bonds, M is the period in each transverse direction.
The two bath faces are distinct for n > 0. -/
namespace SlabHeat3D.Bonded
open scoped BigOperators
noncomputable section

/-- The potential with normal bond strengths `bondW j`. -/
def potential {n M : ℕ} [NeZero M] [BondWeights n] (ν g ε : ℝ) (q : Field n M) : ℝ :=
  (∑ s : Site n M, (ν^2 * q s ^ 2 / 2 + ε * q s ^ 4 / 4)) +
  g/2 * ((∑ j : Fin n, ∑ a : Face M, bondW j*(q (j.succ,a) - q (j.castSucc,a))^2) +
    ∑ s : Site n M, ((q (s.1,shiftY s.2) - q s)^2 + (q (s.1,shiftZ s.2) - q s)^2))

def hamiltonian {n M : ℕ} [NeZero M] [BondWeights n] (ν g ε : ℝ) (q p : Field n M) : ℝ :=
  (∑ s, p s ^ 2 / 2) + potential ν g ε q

end
end SlabHeat3D.Bonded
