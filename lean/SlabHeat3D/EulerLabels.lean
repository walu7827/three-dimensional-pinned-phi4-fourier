import SlabHeat3D.EulerTransfer
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype V] [Fintype I] [DecidableEq I]

/-- Sum over full vertex assignments agreeing with the past and the
current active label. This is only used to identify matrix entries. -/
def selected (s : Finset V) (g : V → I) (x : V) (i : I) (F : (V → I) → ℂ) :=
  ∑ f,if (∀ v ∈ s,f v=g v) ∧ f x=i then F f else 0

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem agree_update (s : Finset V) (g f : V → I) (x : V) (i : I)
    (ok : x ∈ s → g x=i) :
    ((∀ v ∈ s,f v=g v) ∧ f x=i) ↔
      (∀ v ∈ insert x s,f v=Function.update g x i v) := by
  constructor
  · rintro ⟨h,k⟩ v m
    by_cases e : v=x
    · subst v
      simpa using k
    · simpa [e] using h v ((mem_insert.mp m).resolve_left e)
  · intro h
    have k : f x=i := by simpa using h x (mem_insert_self ..)
    refine ⟨fun v m => ?_,k⟩
    by_cases e : v=x
    · subst v
      exact k.trans (ok m).symm
    · simpa [e] using h v (mem_insert_of_mem m)

theorem selected_miss {s : Finset V} {g : V → I} {x : V} {i : I}
    (bad : ¬(x ∈ s → g x=i)) (F : (V → I) → ℂ) :
    selected s g x i F=0 := by
  unfold selected
  apply sum_eq_zero
  intro f _
  apply if_neg
  exact fun h => bad (fun m => (h.1 x m).symm.trans h.2)

theorem selected_last {s : Finset V} (g : V → I) (x : V) (i : I)
    (ok : x ∈ s → g x=i) (cover : ∀ v,v ∈ insert x s) (F : (V → I) → ℂ) :
    selected s g x i F=F (Function.update g x i) := by
  unfold selected
  simp_rw [agree_update s g _ x i ok]
  rw [sum_eq_single (Function.update g x i)]
  · simp
  · intro f _ ne
    exact if_neg fun h => ne (funext fun v => h v (cover v))
  · simp

/-- Expand a single active matrix multiplication. Summing the next
active index forces it to be the label of y, including when y=x. -/
theorem selected_step {s : Finset V} (g : V → I) (x y : V) (i : I)
    (ok : x ∈ s → g x=i) (w : V → I → ℂ) (A : I → I → ℂ) (F : (V → I) → ℂ) :
    selected s g x i (fun f => unpaid (fun v => w v (f v)) s * (A (f x) (f y)*F f)) =
      (if x ∈ s then 1 else w x i) *
        ∑ j,A i j*selected (insert x s) (Function.update g x i) y j
          (fun f => unpaid (fun v => w v (f v)) (insert x s)*F f) := by
  unfold selected
  simp only [mul_sum]
  rw [sum_comm (s:=univ (α:=I))]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (f y)]
  · by_cases h : (∀ v ∈ s,f v=g v) ∧ f x=i
    · have k := (agree_update s g f x i ok).mp h
      rw [if_pos h,if_pos (And.intro k (rfl : f y=f y)),unpaid_step _ s x,h.2]
      ring
    · have k := mt (agree_update s g f x i ok).mpr h
      simp only [if_neg h,if_neg (not_and_of_not_left _ k),mul_zero]
  · intro j _ n
    simp [Ne.symm n]
  · simp

omit [Fintype V] [Fintype I] [DecidableEq I] in
/-- Checking a saved label is exactly the consistency condition in the sum. -/
theorem saved_check (s t : Finset V) (g : V → I) (x : V) (i : I) :
    (saved s (insert x t) g x=(if x ∈ s then some i else none)) ↔ (x ∈ s → g x=i) := by
  by_cases h : x ∈ s <;> simp [saved,h]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem saved_write (s t : Finset V) (g : V → I) (x : V) (i : I) :
    Function.update (saved s (insert x t) g) x (if x ∈ t then some i else none)=
      saved (insert x s) t (Function.update g x i) := by
  funext v
  by_cases h : v=x
  · subst v
    simp [saved]
  · simp [saved,h]

end
end EulerSum
end SlabHeat3D
