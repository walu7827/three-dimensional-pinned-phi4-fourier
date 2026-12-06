import SlabHeat3D.Sep194Leg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "R" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
local notation "Sh" => Equiv.Perm I

omit [NeZero M] in
private theorem change194 (e : MarkLayout k d) (b : Fin 2 → J) (w : Fin d → J)
    (i : Fin 2) (x : J) :
    Function.update (putMarks e b w) (e (.inl i)) x=putMarks e (Function.update b i x) w := by
  funext j
  obtain ⟨r,rfl⟩ := e.surjective j
  cases r with
  | inl l =>
    by_cases h : l=i
    · subst l
      simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Function.update_self]
    rw [Function.update_of_ne (show e (.inl l)≠e (.inl i) from
      fun a => h (Sum.inl.inj (e.injective a)))]
    simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Function.update_of_ne h]
  | inr l =>
    rw [Function.update_of_ne (show e (.inr l)≠e (.inl i) from
      fun a => Sum.inr_ne_inl (e.injective a))]
    simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

theorem first194 (e : MarkLayout k d) (A : G) (P Q : R) (u v : Sh) (K : X) :
    test194 e P Q u v (leg194 A (e (.inl 0)) K)=test194 e (P*A) Q u v K := by
  have upd (x y z : J) : Function.update ![x,y] (0 : Fin 2) z=![z,y] := by
    funext i; fin_cases i <;> simp
  have get (x y : J) (w : Fin d → J) : putMarks e ![x,y] w (e (.inl 0))=x := by simp [putMarks]
  funext z
  simp only [test194,leg194,change194,upd,get,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul,mul_sum]
  conv_rhs =>
    enter [2,z]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem last194 (e : MarkLayout k d) (A : G) (P Q : R) (u v : Sh) (K : X) :
    test194 e P Q u v (leg194 A (e (.inl 1)) K)=test194 e P (Q*A) u v K := by
  have upd (x y z : J) : Function.update ![x,y] (1 : Fin 2) z=![x,z] := by
    funext i; fin_cases i <;> simp
  have get (x y : J) (w : Fin d → J) : putMarks e ![x,y] w (e (.inl 1))=y := by simp [putMarks]
  funext z
  simp only [test194,leg194,change194,upd,get,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul,mul_sum]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end SlabHeat3D.EulerSum
