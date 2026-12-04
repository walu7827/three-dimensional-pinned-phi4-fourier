import SlabHeat3D.SlotContraction
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

/-- Keep the common site and *all* free labels after two position reads. -/
def sameSitePair (A : Matrix I I ℝ) (b : SlotArray J (d+3)) (i : I) (z : J) (t : Fin d → J) :=
  ∑ w, ∑ u, energyPositionRow A i u*energyPositionRow A i w*
    b (slotCons u (slotCons w (slotCons z t)))

def sameSiteSq (A : Matrix I I ℝ) (b : SlotArray J (d+3)) :=
  ∑ t, ∑ i, ∑ z, (sameSitePair A b i z t)^2

omit [DecidableEq I] in
theorem contract_by_pair (A : Matrix I I ℝ) (b : SlotArray J (d+3)) (i : I) (t : Fin d → J) :
    slotContract A b i t=∑ z, energyPositionRow A i z*sameSitePair A b i z t := by
  simp only [slotContract,sameSitePair,Finset.mul_sum]
  iterate 3 apply sum_congr rfl; intro _ _
  ring

theorem position_row_sq (A : Matrix I I ℝ) {L : ℝ}
    (h : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2) (i : I) :
    (∑ z, (energyPositionRow A i z)^2)≤L := by
  simpa [energyPositionRow,Fintype.sum_sum_type,Pi.single_apply,mul_ite,mulVec,dotProduct]
    using h (Pi.single i (1:ℝ))

theorem return_column_bound (A : Matrix I I ℝ) {L : ℝ}
    (h : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2) (b : SlotArray J (d+3)) :
    slotSq (slotReturnColumn A b)≤L*sameSiteSq A b := by
  unfold slotSq sameSiteSq
  rw [slot_sum_tail,Finset.mul_sum]
  refine sum_le_sum (fun t _ => ?_)
  rw [Fintype.sum_sum_type,Finset.mul_sum]
  simp [slotReturnColumn,-Fintype.sum_sum_type]
  refine sum_le_sum (fun i _ => ?_)
  rw [contract_by_pair]
  exact (sum_mul_sq_le_sq_mul_sq univ (energyPositionRow A i)
    (fun z => sameSitePair A b i z t)).trans
    (mul_le_mul_of_nonneg_right (position_row_sq A h i) (sum_nonneg fun _ _ => sq_nonneg _))

theorem slot_adjoint_pair_bound (A : Matrix I I ℝ) {L : ℝ}
    (h : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2) (b : SlotArray J (d+3)) :
    slotSq (slotAdjoint A b)≤(((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ))^2*L*sameSiteSq A b := by
  have e := (slot_sym_contract (slotReturnColumn A b)).trans (return_column_bound A h b)
  rw [mul_assoc _ L]
  simpa only [slotSq,slotAdjoint,mul_pow,neg_sq,←Finset.mul_sum] using
    mul_le_mul_of_nonneg_left e (sq_nonneg (((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ)))

theorem physical_slot_return_bound {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
    (b : SlotArray (SlabCoord (Site n M)) (d+3)) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let V := slabVolume n M
    slotSq (slotAdjoint U⁻¹ b)/V≤
      ((((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ))^2/ν^2)*(sameSiteSq U⁻¹ b/V) := by
  intro U V
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.2
  have e := slot_adjoint_pair_bound U⁻¹ (L:=1/ν^2)
    (fun z => by rw [show U⁻¹ᵀ=U⁻¹ from inv]; exact physical_energy_inverse_root_bound hν hg he hs z) b
  refine (div_le_div_of_nonneg_right e (slab_volume_pos (n:=n) (M:=M)).le).trans_eq ?_
  ring

end
end SlabHeat3D
