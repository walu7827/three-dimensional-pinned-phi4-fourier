import SlabHeat3D.HarmonicCreation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Y" => (fun (j : J) (x : Ph) => energyChart W x j)

theorem harmonic_insertion (a : Fin (k+1) → J) (h : Fin (k+1)) (i : J) (x : Ph) :
    energyChart W x i*energyAppell W ρ (a ∘ pairedTail h) x-
      energyPartial W⁻¹ i (energyAppell W ρ (a ∘ pairedTail h)) x=
      energyAppell W ρ (Function.update a h i) x := by
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  let b := Function.update a h i
  let l := fun r => energyLeg W (b r)
  let v := decodeEnergy W⁻¹ (Pi.single i 1)
  have e : b ∘ pairedTail h=a ∘ pairedTail h := by
    funext j
    have u : pairedTail h j ∈ univ.erase h := by
      rw [←paired_tail_map]
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    exact Function.update_of_ne (mem_erase.mp u).1 _ _
  have t : energyAppell W ρ (a ∘ pairedTail h)=
      appellCoefficient ρ (Y ∘ b) (univ.erase h) := by
    rw [←e,←paired_tail_map]
    funext y
    rw [appell_map]
    rfl
  rw [t]
  have q := harmonic_creation hν he hs b univ h (mem_univ _) x
  rw [show b h=i from Function.update_self ..] at q
  refine Eq.trans (congrArg (fun w => energyChart W x i*
    appellCoefficient ρ (Y ∘ b) (univ.erase h) x-w) ?_) q.symm
  refine (linear_appell_direction l ρ (univ.erase h) x v).trans ?_
  apply sum_congr rfl
  intro j _
  have d : l j v=(if b j=i then 1 else 0) := by
    change energyChart W v (b j)=_
    rw [show energyChart W v=Pi.single i 1 from
      chart_decode_energy W W⁻¹ (physical_energy_root_inverse hν unitSpring he hs).2.1 _,Pi.single_apply]
  rw [d]
  rfl

end
end SlabHeat3D
