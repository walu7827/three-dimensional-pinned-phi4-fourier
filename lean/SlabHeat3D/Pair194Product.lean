import SlabHeat3D.Pair194Cov
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J k

/-- The active legs use 1+D. A differentiated leg can be left out. -/
def mask194 (D : G) (t : Finset (Fin k)) (x y : Fin k → J) :=
  ∏ i, ((1:G) (x i) (y i)+if i ∈ t then D (x i) (y i) else 0)

def partial194 (D : G) (t : Finset (Fin k)) (K : X) (x : Fin k → J) :=
  ∑ y,(mask194 D t x y:ℂ)*K y

theorem empty194 (D : G) (K : X) : partial194 D ∅ K=K := by
  funext x
  have e (y : Fin k → J) : mask194 D ∅ x y=if x=y then 1 else 0 := by
    by_cases h : x=y
    · subst y; simp [mask194]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp [partial194,e,apply_ite Complex.ofReal,ite_mul]

private theorem insert_mask194 (D : G) {t : Finset (Fin k)} {h : Fin k} (ht : h ∉ t)
    (x y : Fin k → J) :
    mask194 D (insert h t) x y=mask194 D t x y+
      ∑ z,D (x h) z*mask194 D t (Function.update x h z) y := by
  let f := fun (u : Finset (Fin k)) (w : Fin k → J) i =>
    (1:G) (w i) (y i)+if i ∈ u then D (w i) (y i) else 0
  let r := ∏ i ∈ univ.erase h,f t x i
  have split (u w) : mask194 D u w y=f u w h * ∏ i ∈ univ.erase h,f u w i :=
    (mul_prod_erase _ (f u w) (mem_univ h)).symm
  have add : (∏ i ∈ univ.erase h,f (insert h t) x i)=r := by
    refine prod_congr rfl fun i hi => ?_
    simp [f,(mem_erase.mp hi).1]
  have upd (z : J) : (∏ i ∈ univ.erase h,f t (Function.update x h z) i)=r := by
    refine prod_congr rfl fun i hi => ?_
    unfold f; rw [Function.update_of_ne (mem_erase.mp hi).1]
  simp_rw [split,add,upd]
  simp [f,ht,Matrix.one_apply,ite_mul,mul_ite,add_mul,r]

theorem insert194 (D : G) {t : Finset (Fin k)} {h : Fin k} (ht : h ∉ t) (K : X) :
    partial194 D (insert h t) K=partial194 D t K+leg194 D h (partial194 D t K) := by
  funext x
  simp only [partial194,insert_mask194 D ht,Pi.add_apply,leg194,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun y z =>
    (D (x h) z:ℂ)*((mask194 D t (Function.update x h z) y:ℂ)*K y))]

end
end SlabHeat3D.EulerSum
