import SlabHeat3D.Period44Steps
import SlabHeat3D.Period44Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]

open Fin.CommRing

/-- The entrywise product keeps paths with the same displacement. At
fixed truncation the wrap map eventually separates every unequal pair. -/
theorem fixed44_pointwise {A B : Boards44} (a : Fixed44 A) (b : Fixed44 B) :
    Fixed44 (fun n M => Matrix.of fun i j => A n M i j*B n M i j) := by
  obtain ⟨ι,_,d,c,p⟩ := a
  obtain ⟨κ,_,e,f,q⟩ := b
  refine ⟨ι × κ,inferInstance,fun t => d t.1,
    fun t => if d t.1=e t.2 then c t.1*f t.2 else 0,?_⟩
  intro m _ hm
  have sep : ∀ᶠ n in atTop,∀ s : ι,∀ t : κ,
      wrapStep n (m n) (d s)=wrapStep n (m n) (e t) ↔ d s=e t :=
    eventually_all.mpr fun s => eventually_all.mpr fun t => wrap_separates hm _ _
  filter_upwards [p m hm,q m hm,sep] with n h k r
  ext i j
  rw [h,k,Fintype.sum_prod_type,Matrix.of_apply,Matrix.sum_apply,Matrix.sum_apply,
    Matrix.sum_apply,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum,Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  by_cases l : j=i+wrapStep n (m n) (d s)
  · subst j
    simp [move44,r s t,mul_ite]
  · simp [move44,l]

theorem fixed44_cube {A : Boards44} (a : Fixed44 A) :
    Fixed44 (fun n M => cubeGreen44 (A n M)) := by
  simpa only [cubeGreen44,Matrix.of_apply,pow_succ,pow_zero,one_mul] using
    fixed44_pointwise (fixed44_pointwise a a) a

theorem fixed44_diagonal {A : Boards44} (a : Fixed44 A) :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)],Tendsto m atTop atTop →
      ∀ᶠ n in atTop,∀ i,A n (m n) i i=d := by
  obtain ⟨ι,_,e,c,p⟩ := a
  refine ⟨∑ t,if e t=0 then c t else 0,?_⟩
  intro m _ hm
  have sep : ∀ᶠ n in atTop,∀ t : ι,
      wrapStep n (m n) (e t)=wrapStep n (m n) 0 ↔ e t=0 :=
    eventually_all.mpr fun t => wrap_separates hm _ _
  filter_upwards [p m hm,sep] with n h r i
  rw [h,Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  have z : wrapStep n (m n) 0=0 := by simp [wrapStep]
  have k := r t
  rw [z] at k
  simp [move44,eq_comm (a:=i),k]

end
end SlabHeat3D.EulerSum
