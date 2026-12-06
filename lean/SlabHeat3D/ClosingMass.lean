import SlabHeat3D.MixedRootBasis
import SlabHeat3D.PeriodicHartreeGeometry
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "E" => (closingIncidence (n:=n) (M:=M))

private theorem closing_faces (hn : 0<n) :
    E*Eᵀ=Matrix.diagonal (fun _ => (2:ℝ)) := by
  ext a b
  change (E *ᵥ E b) a=_
  rw [closing_incidence_action,Matrix.diagonal_apply]
  have d := faces_disjoint hn a b
  have e := (faces_disjoint hn b a).symm
  have l : left (n:=n) a=left b ↔ a=b := by simp [left]
  have r : right (n:=n) a=right b ↔ a=b := by simp [right]
  simp only [closingIncidence,Pi.sub_apply,Pi.single_apply,if_neg d,if_neg e,l,r]
  split <;> norm_num

/-- Restoring the missing springs costs only the area of the faces in
squared HS mass. At a single layer the closing incidence is zero. -/
theorem closing_mass_bound :
    rootMass (Eᵀ*E)≤4*area M := by
  rcases n with _|n
  · have e : (closingIncidence (n:=0) (M:=M))=0 := by
      ext a i
      have z : right (n:=0) a=left a := by rfl
      simp [closingIncidence,z]
    rw [e]
    simp [rootMass,area]
  rw [root_mass_trace,transpose_mul,transpose_transpose,←Matrix.mul_assoc,trace_mul_cycle]
  have e := closing_faces (M:=M) (Nat.succ_pos n)
  rw [←Matrix.mul_assoc (closingIncidence (n:=n+1) (M:=M)),e,Matrix.mul_assoc,e,diagonal_mul_diagonal,trace_diagonal]
  simp only [sum_const,card_univ,card_face,nsmul_eq_mul,Nat.cast_pow,area]
  exact le_of_eq (by ring)

end
end SlabHeat3D
