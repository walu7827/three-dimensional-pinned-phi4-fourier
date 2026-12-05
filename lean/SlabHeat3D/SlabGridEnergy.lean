import SlabHeat3D.SlabCharacters
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
def gridTransform (v : Site n M → ℂ) (k : SlabGrid n M) :=
  ∑ x,slabChar k x*v x

theorem grid_transform_shift (v : Site n M → ℂ) (k : SlabGrid n M) (h : Site n M) :
    gridTransform (fun x => v (x+h)) k=slabChar k (-h)*gridTransform v k := by
  unfold gridTransform
  rw [←Equiv.sum_comp (Equiv.addRight h) (fun x => slabChar k x*v x),mul_sum]
  apply sum_congr rfl
  intro x _
  change _=slabChar k (-h)*(slabChar k (x+h)*v (x+h))
  rw [←mul_assoc,←slab_char_add,show -h+(x+h)=x by abel]

/-- Counting measure on both sides. The volume cancels in the operator estimate. -/
theorem slab_grid_energy (v : Site n M → ℂ) :
    cMass (gridTransform v)=slabVolume n M*cMass v := by
  have e (x y : Site n M) :
      (∑ k : SlabGrid n M,conj (slabChar k x*v x)*(slabChar k y*v y))=
      if y=x then (slabVolume n M:ℂ)*(‖v x‖:ℂ)^2 else 0 := by
    have a (k : SlabGrid n M) :
        conj (slabChar k x*v x)*(slabChar k y*v y)=
        slabChar k (-x+y)*(conj (v x)*v y) := by
      rw [map_mul,slab_char_conj,slab_char_add]
      ring
    simp_rw [a]
    rw [←sum_mul,slab_char_sum]
    simp only [neg_add_eq_zero]
    by_cases h : y=x
    · simp [h,Complex.conj_mul']
    · simp [h,Ne.symm h]
  apply Complex.ofReal_injective
  unfold cMass gridTransform
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  simp only [Complex.ofReal_pow,←Complex.conj_mul',map_sum]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [e]
  simp [Complex.conj_mul']

def gridPair (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :=
  gridTransform (fun x => v (energyIndex i x)) k

theorem grid_pair_energy (v : J → ℂ) :
    ∑ k,cMass (gridPair v k)=slabVolume n M*cMass v := by
  unfold gridPair cMass
  rw [sum_comm]
  change (∑ i,cMass (gridTransform (fun x => v (energyIndex i x))))=_
  simp_rw [slab_grid_energy]
  rw [Fintype.sum_bool,Fintype.sum_sum_type,mul_add,add_comm]
  rfl

end
end SlabHeat3D
