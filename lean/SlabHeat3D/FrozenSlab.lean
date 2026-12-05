import SlabHeat3D.SlabGridEnergy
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
def readMode (t : SlabMode) (v : J → ℂ) (a : J) :=
  if packetMomentum a=t.output then v (energyIndex t.input (packetSite a+modeStep t n M)) else 0

variable {ι : Type*} [Fintype ι]

def frozenSlab (P : ι → SlabMode) (X : ℝ) (v : J → ℂ) (a : J) :=
  ∑ l,(P l).coeff X*readMode (P l) v a

private theorem grid_read_mode (t : SlabMode) (X : ℝ) (v : J → ℂ) (k : SlabGrid n M)
    (i : Bool) :
    gridPair (fun a => t.coeff X*readMode t v a) k i=
      ∑ j,modeSymbol t (gridPoint X k) i j*gridPair v k j := by
  have e := grid_transform_shift (fun x => v (energyIndex t.input x)) k (modeStep t n M)
  rw [slab_char_step] at e
  by_cases h : i=t.output
  · simp only [gridPair,gridTransform,readMode,(energy_index_read _ _).1,
      (energy_index_read _ _).2,modeSymbol,if_pos h,ite_mul,zero_mul,sum_ite_eq',modeValue,gridPoint]
    unfold gridTransform at e
    rw [if_pos (Finset.mem_univ _),mul_assoc (t.coeff X),←e,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  · simp only [gridPair,gridTransform,readMode,(energy_index_read _ _).2,modeSymbol,if_neg h,
      mul_zero,zero_mul,sum_const_zero]

theorem grid_frozen_slab (P : ι → SlabMode) (X : ℝ) (v : J → ℂ) (k : SlabGrid n M)
    (i : Bool) :
    gridPair (frozenSlab P X v) k i=
      ∑ j,slabSymbol P (gridPoint X k) i j*gridPair v k j := by
  conv_lhs => simp only [gridPair,gridTransform,frozenSlab,mul_sum]; rw [sum_comm]
  conv_rhs => simp only [slabSymbol,sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun l _ => grid_read_mode (P l) X v k i

/-- Apply the two-polarization bound at each frequency before summing. -/
theorem frozen_slab_bound (P : ι → SlabMode) {C : ℝ} (cp : 0≤C)
    (hc : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ w : Bool → ℂ,
      cLength (fun i => ∑ j,slabSymbol P x i j*w j)≤C*cLength w)
    (b : N) (v : J → ℂ) :
    cLength (frozenSlab P (rowPosition b) v)≤C*cLength v := by
  apply coeff_of_square cp
  change cMass _≤_
  apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
  rw [←grid_pair_energy,mul_left_comm (slabVolume n M),←grid_pair_energy,mul_sum]
  apply sum_le_sum
  intro k _
  have a := pow_le_pow_left₀ (coeff_nonneg _)
    (hc (gridPoint (rowPosition b) k) (row_position_mem b) (gridPair v k)) 2
  rw [mul_pow,c_length_sq,c_length_sq] at a
  simpa only [cMass,grid_frozen_slab] using a

end
end SlabHeat3D
