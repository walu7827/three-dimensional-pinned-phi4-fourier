import SlabHeat3D.Read192Physical
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Z" => ((0,0,0) : RelativeStep)
local notation "A" => fun (B : Mat) => energyPositionRow B⁻¹

/-- The permutation lists the three input labels first, followed by all
untouched labels. The common site remains a free index. -/
def triple197 (B : Mat) (σ : P) (X : ComplexSlots J (k+3)) (v : Fin k → J) (i : S) :=
  ∑ z : J,∑ y : J,∑ x : J,
    ((A B i z:ℂ)*(A B i y:ℂ)*(A B i x:ℂ))*
      X (slotPerm σ.symm (slotCons x (slotCons y (slotCons z v))))

/-- R22 (195) sends momentum back. The projection in (198) sends position. -/
def send197 (B : Mat) (b : Bool) (T : (Fin k → J) → S → ℂ) : ComplexSlots J (k+1) :=
  fun v => ∑ i,(siteReadingRow B⁻¹ b i (v 0):ℂ)*T (slotTail v) i

def pair197 (σ : P) : MarkLayout (k+3) (k+1) :=
  (preceding192 0).trans σ

def hasOld197 (σ : P) : Prop :=
  3≤(σ 0).val ∨ 3≤(σ (Fin.succ 0)).val ∨ 3≤(σ (Fin.succ (Fin.succ 0))).val

open Fin.CommRing

theorem zero_offset197 (B : Mat) (e : MarkLayout (k+3) (k+1)) (X : ComplexSlots J (k+3)) :
    offset193 Z B 0 e (fun _ => false) X=
      read193 (rows193 n M Z) B 0 e (fun _ => false) X := by
  funext v
  simp [offset193,wrapStep,show ((0:Fin (n+1)),(0:ZMod M),(0:ZMod M))=(0:S) from rfl]

theorem read_pair197 (B : Mat) (σ : P) (X : ComplexSlots J (k+3)) (v : Fin k → J) (i : S) :
    triple197 B σ X v i=∑ z,(A B i z:ℂ)*
      read193 (rows193 n M Z) B 0 (pair197 σ) (fun _ => false) X (slotCons z v,i) := by
  have hz : wrapStep n M Z=0 := by simp [wrapStep]
  have put (x y z : J) :
      putMarks (pair197 σ) ![x,y] (slotCons z v)=
        slotPerm σ.symm (slotCons x (slotCons y (slotCons z v))) := by
    have eq : placeAt (0:Fin (k+2)) y (slotCons z v)=slotCons y (slotCons z v) := by
      funext j
      cases j using Fin.cases with
      | zero => exact place_same _ _ _
      | succ j => simpa using place_other (0:Fin (k+2)) y (slotCons z v) j
    rw [←eq,←put_preceding192]
    rfl
  unfold triple197
  apply sum_congr rfl; intro z _
  rw [read193,sum_two_coordinates,sum_comm]
  simp only [put,readWeight193,Fin.prod_univ_two,rows193,Matrix.cons_val_zero,
    Matrix.cons_val_one,Equiv.refl_apply,hz,show Equiv.addRight (0:S) i=i from add_zero i,
    reading_row_zero,position_site_row,Complex.ofReal_mul,mul_sum]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  ring

end
end SlabHeat3D.EulerSum
