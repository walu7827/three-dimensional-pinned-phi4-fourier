import SlabHeat3D.WickInsertion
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
local notation "I" => Site n M
local notation "Mat" => Matrix I I ℝ

/-- Transpose a single labelled replacement, with no symmetry assumption
on the test tensor. -/
theorem wick_transpose (V : Mat) (K F : (Fin k → J) → ℂ) :
    (∑ a,(∑ h,∑ i,(energyDriftMatrix V (a h) i:ℂ)*F (Function.update a h i))*K a)=
      ∑ a,F a*(∑ h,∑ i,(energyDriftMatrix V i (a h):ℂ)*K (Function.update a h i)) := by
  simp only [sum_mul,mul_sum]
  rw [sum_comm,sum_comm (f:=fun a h => ∑ i,F a*((energyDriftMatrix V i (a h):ℂ)*K (Function.update a h i)))]
  refine sum_congr rfl fun h _ => ?_
  let swap := fun p : (Fin k → J) × J => (Function.update p.1 h p.2,p.1 h)
  have inv : Function.Involutive swap := by
    rintro ⟨a,i⟩
    simp [swap]
  let e : ((Fin k → J) × J) ≃ ((Fin k → J) × J) := ⟨swap,swap,inv,inv⟩
  have r := e.sum_comp (fun p => F p.1*((energyDriftMatrix V p.2 (p.1 h):ℂ)*K (Function.update p.1 h p.2)))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at r
  rw [←r]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  simp [e,swap,mul_comm,mul_assoc]

end
end SlabHeat3D
