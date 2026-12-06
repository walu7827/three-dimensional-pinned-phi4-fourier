import SlabHeat3D.Polar206Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
variable {k : ℕ}
local notation "X" => ComplexSlots J (k+1)
local notation "Root" => Matrix I I ℝ

def comm207 {ι : Type} [Fintype ι] (A Z : Matrix ι ι ℝ) := A*Z-Z*A

theorem leg_diff207 (A D : G) (h : Fin (k+1)) (x : X) :
    leg194 (A-D) h x=leg194 A h x-leg194 D h x :=
  (mark204 h x).map_sub _ _

private theorem other207 (A Z : G) (h l : Fin (k+1)) (q : l≠h) (x : X) :
    leg194 A l (leg194 Z h x)=leg194 Z h (leg194 A l x) := by
  funext v
  simp only [leg194,Function.update_of_ne q,Function.update_of_ne q.symm,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Function.update_comm q,mul_left_comm]

/-- All other legs commute exactly. The remaining commutator uses the
transpose of the open drift, as in the original source pairing. -/
theorem harmonic_comm207 (A : Root) (Z : G) (h : Fin (k+1)) (x : X) :
    leg194 (comm207 (energyDriftMatrix A)ᵀ Z) h x=
      harmonicAction A (leg194 Z h x)-leg194 Z h (harmonicAction A x) := by
  let C := (energyDriftMatrix A)ᵀ
  have e (y : X) : harmonicAction A y=fun v => ∑ l,leg194 C l y v := rfl
  rw [comm207,leg_diff207,compose203,compose203,e,e]
  funext v
  rw [Pi.sub_apply,Pi.sub_apply]
  have z : leg194 Z h (fun u => ∑ l,leg194 C l x u) v=
      ∑ l,leg194 Z h (leg194 C l x) v := by
    simp only [leg194,mul_sum]
    rw [sum_comm]
  rw [z,←sum_sub_distrib,sum_eq_single h]
  · intro l _ q
    rw [other207 C Z h l q,sub_self]
  · simp

end
end SlabHeat3D.EulerSum
