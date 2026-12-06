import SlabHeat3D.Static44Expansion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ

open Fin.CommRing
abbrev Boards44 := (∀ n M : ℕ, [NeZero M] → Matrix (Site n M) (Site n M) ℝ)

def move44 (d : RelativeStep) (c : ℝ) : Root :=
  Matrix.of fun i j => if j=i+wrapStep n M d then c else 0

/-- The coefficients and displacements are chosen once, before the two
periods grow. Only coincidence of wrapped displacements needs a size limit. -/
def Fixed44 (A : Boards44) : Prop :=
  ∃ (ι : Type) (inst : Fintype ι) (d : ι → RelativeStep) (c : ι → ℝ),
    ∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)], Tendsto m atTop atTop →
      ∀ᶠ n in atTop,A n (m n)=∑ t ∈ @Finset.univ ι inst,move44 (d t) (c t)

theorem fixed44_move (d : RelativeStep) (c : ℝ) :
    Fixed44 (fun _ _ => move44 d c) :=
  ⟨Unit,inferInstance,fun _ => d,fun _ => c,fun _ _ _ => Eventually.of_forall fun _ => by simp⟩

theorem fixed44_add {A B : Boards44} (a : Fixed44 A) (b : Fixed44 B) :
    Fixed44 (fun n M => A n M+B n M) := by
  obtain ⟨ι,_,d,c,p⟩ := a
  obtain ⟨κ,_,e,f,q⟩ := b
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim d e,Sum.elim c f,?_⟩
  intro m _ hm
  filter_upwards [p m hm,q m hm] with n h k
  rw [h,k,Fintype.sum_sum_type]
  rfl

theorem move44_mul (d e : RelativeStep) (c f : ℝ) :
    (move44 d c:Root)*move44 e f=move44 (d+e) (c*f) := by
  have w : wrapStep n M (d+e)=wrapStep n M d+wrapStep n M e := by
    simp [wrapStep,Prod.mk_add_mk]
  ext i j
  rw [Matrix.mul_apply,sum_eq_single (i+wrapStep n M d)]
  · simp [move44,w,add_assoc,mul_ite]
  · intro l _ ne
    simp [move44,ne]
  · simp

theorem fixed44_mul {A B : Boards44} (a : Fixed44 A) (b : Fixed44 B) :
    Fixed44 (fun n M => A n M*B n M) := by
  obtain ⟨ι,_,d,c,p⟩ := a
  obtain ⟨κ,_,e,f,q⟩ := b
  refine ⟨ι × κ,inferInstance,fun t => d t.1+e t.2,fun t => c t.1*f t.2,?_⟩
  intro m _ hm
  filter_upwards [p m hm,q m hm] with n h k
  rw [h,k,Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum,move44_mul]

end
end SlabHeat3D.EulerSum
