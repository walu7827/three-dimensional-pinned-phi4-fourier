import SlabHeat3D.End152Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

/-- Three physical position rows and the momentum row of the energy
Hessian, with the sign of the actual Hartree perturbation. -/
def forceRows152 (e : ℝ) (A : Mat) (l : S) (b : J) := (e:ℂ)*(-A (.inr l) b)

theorem forceTensor152 (A : Mat) :
    (ε:ℂ) • fourthInput U A=
      energyAppellTensor U (referenceGibbs U) (triple148 U (forceRows152 ε A)) := by
  funext x
  simp only [fourthInput,←fourth_tensor_read p a s,return_site_row,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,energyAppellTensor,triple148,Finset.mul_sum]
  rw [sum_comm (s:=univ (α:=Fin 4 → J))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (u 3)]
  · simp [attachThree,attachLeg,fourthSingle,slotTail,posQuartic148,forceRows152]
    ring
  · intro b _ h
    simp [attachThree,attachLeg,fourthSingle,slotTail,Ne.symm h]
  · simp

theorem symmetric152 (X : Mat) (i j : J) : hessian152 U X i j=hessian152 U X j i := by
  have t : (hessian152 U X)ᵀ=hessian152 U X := by
    simp only [hessian152,transpose_mul,transpose_add,transpose_transpose,Matrix.mul_assoc]
    rw [add_comm Xᵀ X]
  exact (congrArg (fun A => A i j) t).symm

def forceHessian152 (A : Mat) (T ξ : ℝ) :=
  hessian152 U (odd152 (rawQ152 p a s A T ξ))

def forceLow152 (A : Mat) (T ξ : ℝ) :=
  fourthWick U (returnInputMatrix U (forceDiagonal U (testQ152 p a s A T ξ)))

theorem forceSplit152 (A : Mat) (T ξ : ℝ) :
    hartreePerturbation (hartreeProfile n M p zero_le_one a s) (testQ152 p a s A T ξ)=
      fourthInput U (forceHessian152 p a s A T ξ)+forceLow152 p a s A T ξ :=
  sub_eq_iff_eq_add.mp (return_force_split p a s (symmetric152 p a s _))

end
end SlabHeat3D.EulerSum
