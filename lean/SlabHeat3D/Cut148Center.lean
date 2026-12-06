import SlabHeat3D.Cut148Chart
import SlabHeat3D.Cut148Mirror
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
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

open Matrix

theorem eval148_center (X : Mat) (h : ∀ b c,X (packetMirror b) (packetMirror c)= -X b c)
    (x : Ph) :
    eval148 U G x (pull148 U X)=wick152 U (odd152 X) x := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  have e : odd152 X+(odd152 X)ᵀ=X+Xᵀ := by
    ext i j
    simp only [odd152,of_apply,packetOdd,packetSym,h,transpose_apply,add_apply]
    ring
  have k : hessian152 U (odd152 X)=pull148 U X+(pull148 U X)ᵀ := by
    simp only [hessian152,e,pull148,transpose_mul,transpose_transpose,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have q (b c) : two148 U G x b c=two148 U G x c b := by
    have w : slotPerm (Equiv.swap 0 1) ![c,b]= ![b,c] := by
      funext i
      fin_cases i <;> rfl
    unfold two148
    rw [←w,energy_appell_perm]
  let D := pull148 U X
  have r : (∑ i,∑ j,two148 U G x i j*D j i)=eval148 U G x D := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [q]
  rw [center152 p a s,k,energyAppellTensor,←Equiv.sum_comp (finTwoArrowEquiv J).symm,
    Fintype.sum_prod_type]
  change eval148 U G x D=∑ i,∑ j,two148 U G x i j*((1/2:ℂ)*(D i j+D j i))
  simp only [mul_left_comm _ (1/2:ℂ),mul_add,sum_add_distrib,←mul_sum]
  rw [r]
  unfold eval148
  ring

theorem wick148_sum (V : Root) (F : Fin 4 × Fin 3 → Mat) :
    wick152 V (∑ j,F j)=∑ j,wick152 V (F j) := by
  let f : Mat →+ (Ph → ℂ) :=
    { toFun := wick152 V
      map_zero' := by simpa only [zero_smul] using wick152_scale V 0 0
      map_add' := wick152_add V }
  exact map_sum f F univ

end
end SlabHeat3D.EulerSum
