import SlabHeat3D.Read192Pair
import SlabHeat3D.Read192Complement
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {d : ℕ}

def physicalSlice192 (B : Mat) (T : J → ℂ) (b : Bool) (i : S) :=
  ∑ y,(readingRowAt B 0 b i y:ℂ)*T y

variable {e : MarkLayout (d+1+3) (d+1+1)} {r : Fin 2} {f : Fin (d+1+1)} {z : Fin (d+1+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))
    {q : Fin (d+1)} (hq : e (.inl (r.succAbove 0))=q.succ.succ.succ)

include hm hf hz zm zf hq in
theorem previous_pair192 (B : Mat) (X : ComplexSlots J (d+2)) (u v : Equiv.Perm S)
    (b : Bool) (j : S) (w : Fin (d+1) → J) :
    physicalSlice192 B (fun y => rest192 B e r f z X (u j) y w) b (v j)=
      (initialReading B 0 (u j) (complement192 e r f z q w).1:ℂ)*
        read193 ![u,v] B 0 (preceding192 q) ![true,b] X ((complement192 e r f z q w).2,j) := by
  rw [physicalSlice192,preceding_read192,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [rest192,split_labels192 hm hf hz zm zf hq,attachLeg,slot_head_cons,slot_tail_cons]
  exact mul_left_comm _ _ _

include hm hf hz zm zf hq in
theorem previous_mass192 (X : ComplexSlots J (d+2)) (u v : Equiv.Perm S) (b : Bool) :
    (∑ j,∑ w,‖physicalSlice192 U (fun y => rest192 U e r f z X (u j) y w) b (v j)‖^2)≤
      readingScale ν ^ 2*cMass (read193 ![u,v] U 0 (preceding192 q) ![true,b] X) := by
  classical
  let T := read193 ![u,v] U 0 (preceding192 q) ![true,b] X
  unfold cMass
  rw [Fintype.sum_prod_type (α₁:=Fin d → J),sum_comm (s:=univ (α:=Fin d → J)),mul_sum]
  apply sum_le_sum; intro j _
  let g := fun x : J × (Fin d → J) => ‖(initialReading U 0 (u j) x.1:ℂ)*T (x.2,j)‖^2
  have inj := complement_injective192 (n:=n) (M:=M) hm hf hz zm zf hq
  simp_rw [previous_pair192 hm hf hz zm zf hq U X u v b j]
  change (∑ w,g (complement192 e r f z q w))≤_
  rw [←sum_image (f:=g) inj.injOn]
  refine (sum_le_univ_sum_of_nonneg (fun x => show 0≤g x from sq_nonneg _)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum,←sum_mul]
  exact mul_le_mul_of_nonneg_right (initial_reading_mass p zero_le_one a s le_rfl (u j))
    (sum_nonneg fun _ _ => sq_nonneg _)

end
end SlabHeat3D.EulerSum
