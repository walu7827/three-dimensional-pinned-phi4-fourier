import SlabHeat3D.Double148Graph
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

local notation "Edge" => S → S → ℂ
local notation "Rows" => S → J → ℂ
local notation "Board" => Bool → S

def boards148 (X : Type*) : (Vertex148 → X) ≃ (Bool → X) × (Bool → X) where
  toFun f := (fun i => f (false,i),fun i => f (true,i))
  invFun q v := if v.1 then q.2 v.2 else q.1 v.2
  left_inv f := by funext ⟨b,c⟩; cases b <;> rfl
  right_inv q := rfl

def cross148 (F : Rows) : Edge := fun i j => ∑ b,F i b*conj (F j b)

def wire148 (P D E : Edge) (F G : Rows) : Fin 8 → Edge :=
  ![P,(fun i j => conj (P i j)),D,E,(fun i j => conj (D i j)),
    (fun i j => conj (E i j)),cross148 F,cross148 G]

def node148 (r : Side148) (P D E : Edge) (f : Board) :=
  P (f false) (f true)*D (f (r 2)) (f (r 3))*E (f (r 4)) (f (r 5))

def open148 (r : Side148) (P D E : Edge) (F G : Rows) : Mat :=
  Matrix.of fun b c => ∑ f : Board,node148 r P D E f*(F (f (r 0)) b*G (f (r 1)) c)

theorem square148 (r : Side148) (P D E : Edge) (F G : Rows) :
    graphSum (start148 r) (stop148 r) (wire148 P D E F G) (fun _ _ => 1)=
      ((rowHS (open148 r P D E F G)^2:ℝ):ℂ) := by
  rw [graphSum,←(boards148 S).symm.sum_comp,Fintype.sum_prod_type,row_hs_sq]
  simp only [Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,
    open148,Matrix.of_apply,map_sum,sum_mul,mul_sum]
  conv_rhs =>
    arg 2
    ext b
    rw [sum_comm]
    arg 2
    ext f
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext f
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  let x := (boards148 S).symm (f,g)
  have h : (∏ e,edgeWeight (start148 r) (stop148 r) (wire148 P D E F G) x e)=
      P (f false) (f true)*(conj (P (g false) (g true))*
      (D (f (r 2)) (f (r 3))*(E (f (r 4)) (f (r 5))*
      (conj (D (g (r 2)) (g (r 3)))*(conj (E (g (r 4)) (g (r 5)))*
      (cross148 F (f (r 0)) (g (r 0))*(cross148 G (f (r 1)) (g (r 1))*1))))))) := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
    rfl
  rw [prod_const_one,one_mul,h]
  simp only [cross148,node148,map_mul,mul_one]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

end
end SlabHeat3D.EulerSum
