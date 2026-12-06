import SlabHeat3D.Sep194Read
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

/-- A one-body matrix acting on coefficients, so the drift uses Cᵀ. -/
def leg194 (A : G) (h : Fin k) (K : X) (z : Fin k → J) :=
  ∑ x,(A (z h) x:ℂ)*K (Function.update z h x)

theorem leg_mass194 (A : G) (h : Fin k) (K : X) :
    cMass (leg194 A h K)≤‖A‖^2*cMass K := by
  cases k with
  | zero => exact Fin.elim0 h
  | succ k =>
    unfold cMass
    rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),
      ←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h) (fun z => ‖K z‖^2),
      Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
      sum_comm (f:=fun x v => ‖K ((Fin.insertNthEquiv (fun _ => J) h) (x,v))‖^2),mul_sum]
    apply sum_le_sum; intro v _
    change (∑ x,‖leg194 A h K (h.insertNth x v)‖^2)≤‖A‖^2*∑ x,‖K (h.insertNth x v)‖^2
    simp only [leg194,Fin.insertNth_apply_same,Fin.update_insertNth]
    exact array_bound_complex (array192 (le_refl ‖A‖)) (fun x => K (h.insertNth x v))

theorem free194 (e : MarkLayout k d) (A : G) (h : Fin d) (P Q : R) (u v : Sh) (K : X) :
    cLength (test194 e P Q u v (leg194 A (e (.inr h)) K))≤
      ‖A‖*cLength (test194 e P Q u v K) := by
  have upd (b : Fin 2 → J) (w : Fin d → J) (x : J) :
      Function.update (putMarks e b w) (e (.inr h)) x=putMarks e b (Function.update w h x) := by
    funext j
    obtain ⟨r,rfl⟩ := e.surjective j
    cases r with
    | inl i =>
      rw [Function.update_of_ne (show e (.inl i)≠e (.inr h) from
        fun a => Sum.inl_ne_inr (e.injective a))]
      simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    | inr i =>
      by_cases z : i=h
      · subst i; simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Function.update_self]
      rw [Function.update_of_ne (show e (.inr i)≠e (.inr h) from
        fun a => z (Sum.inr.inj (e.injective a)))]
      simp only [putMarks,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Function.update_of_ne z]
  have eq (w : Fin d → J) (i : I) :
      test194 e P Q u v (leg194 A (e (.inr h)) K) (w,i)=
      leg194 A h (fun z => test194 e P Q u v K (z,i)) w := by
    have t (b : Fin 2 → J) : putMarks e b w (e (.inr h))=w h := by simp [putMarks]
    simp only [test194,leg194,upd,t,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (norm_nonneg _) (coeff_nonneg _))).mp
  rw [mul_pow,c_length_sq,c_length_sq]
  unfold cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun w i => ‖test194 e P Q u v K (w,i)‖^2),mul_sum]
  simp_rw [eq]
  exact sum_le_sum fun i _ => leg_mass194 A h (fun z => test194 e P Q u v K (z,i))

end
end SlabHeat3D.EulerSum
