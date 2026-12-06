import SlabHeat3D.EulerLabels
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype V] [Fintype I] [DecidableEq I]

def edgeWeight (a b : E → V) (A : E → I → I → ℂ) (f : V → I) (e : E) :=
  A e (f (a e)) (f (b e))

def remainder (a b : E → V) (A : E → I → I → ℂ) (w : V → I → ℂ)
    (s : Finset E) (seen : Finset V) (y : V) (j : I) (f : V → I) :=
  unpaid (fun v => w v (f v)) seen *
    ((∏ e ∈ s,edgeWeight a b A f e)*(if f y=j then 1 else 0))

/-- Basis expansion at an arbitrary cut of the tour. The earlier
assignments occur only in the saved registers and the consistency test. -/
theorem transfer_entry {a b : E → V} {x y : V} {l : List (E × V)} {s : Finset E}
    (h : Trail a b x l y s) (A : E → I → I → ℂ) (w : V → I → ℂ)
    (j i : I) (seen : Finset V) (g : V → I)
    (cover : ∀ v,v ∈ seen ∨ v ∈ vertices x l) :
    transfer a A w j seen x l i (saved seen (vertices x l) g) =
      selected seen g x i (remainder a b A w s seen y j) := by
  induction h generalizing i seen g with
  | stop x =>
    have v : vertices x ([] : List (E × V))=insert x (∅ : Finset V) := by simp [vertices]
    rw [transfer,visit,v,if_congr (saved_check seen ∅ g x i) rfl rfl]
    split
    next ok =>
      have m : ∀ u,u ∈ insert x seen := fun u => by
        simpa [vertices,or_comm] using cover u
      have e : insert x seen=univ := eq_univ_of_forall m
      rw [saved_write,selected_last g x i ok m]
      unfold remainder
      rw [unpaid_step _ seen x,e]
      have z : saved (univ : Finset V) ∅ (Function.update g x i)=blank V I := by
        funext u
        simp [saved,blank]
      simp [terminal,z,unpaid]
    next bad => exact (selected_miss bad _).symm
  | @step x y z e l s jn n _ ih =>
    have k : ∀ v,v ∈ insert x seen ∨ v ∈ vertices y l := by
      intro v
      have u := cover v
      rw [vertices_step,mem_insert] at u
      rw [mem_insert]
      tauto
    rw [transfer,visit,vertices_step,if_congr (saved_check seen (vertices y l) g x i) rfl rfl]
    split
    next ok =>
      rw [saved_write,crossEdge]
      simp_rw [fun t => ih t (insert x seen) (Function.update g x i) k]
      have u := selected_step g x y i ok w (along a A x e)
        (fun f => (∏ d ∈ s,edgeWeight a b A f d)*(if f z=j then 1 else 0))
      refine Eq.trans u.symm ?_
      apply congrArg (selected seen g x i)
      funext f
      have p : edgeWeight a b A f e=along a A x e (f x) (f y) := along_entry jn A f
      rw [remainder,prod_insert n,p,mul_assoc (along a A x e _ _)]
    next bad => exact (selected_miss bad _).symm

def graphSum [Fintype E] (a b : E → V) (A : E → I → I → ℂ) (w : V → I → ℂ) :=
  ∑ f : V → I,(∏ v,w v (f v)) * ∏ e,edgeWeight a b A f e

/-- Close the walk by taking the trace over the starting label. All
storage registers start and end in the single blank state. -/
theorem trace_expansion [Fintype E] {a b : E → V} {x : V} {l : List (E × V)}
    (h : Trail a b x l x univ) (cover : ∀ v,v ∈ vertices x l)
    (A : E → I → I → ℂ) (w : V → I → ℂ) :
    (∑ i, transfer a A w i ∅ x l i (blank V I))=graphSum a b A w := by
  have d (i : I) := transfer_entry h A w i i ∅ (fun _ => i) (fun v => Or.inr (cover v))
  have z (i : I) : saved ∅ (vertices x l) (fun _ => i)=blank V I := by
    funext v
    simp [saved,blank]
  simp_rw [z] at d
  simp_rw [d,selected]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (f x)]
  · simp [remainder,unpaid]
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

end
end EulerSum
end SlabHeat3D
