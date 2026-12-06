import SlabHeat3D.EulerTrail
import SlabHeat3D.EulerRegister
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype V] [Fintype I] [DecidableEq I]

def along (a : E → V) (A : E → I → I → ℂ) (x : V) (e : E) :=
  if a e=x then A e else fun i j => A e j i

omit [DecidableEq E] [Fintype V] [Fintype I] [DecidableEq I] in
theorem along_entry {a b : E → V} {x y : V} {e : E}
    (h : Joins a b e x y) (A : E → I → I → ℂ) (f : V → I) :
    A e (f (a e)) (f (b e))=along a A x e (f x) (f y) := by
  unfold along
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · simp [u,v]
  · by_cases d : y=x
    · simp [u,v,d]
    · simp [u,v,d]

/-- On a basis assignment the registers at this cut are precisely the
vertices occurring on both sides. -/
def saved (seen future : Finset V) (f : V → I) : Memory V I :=
  fun v => if v ∈ seen ∧ v ∈ future then some (f v) else none

def blank (V I : Type*) : Memory V I := fun _ => none

def terminal (j : I) : Wave V I :=
  fun i m => if i=j ∧ m=blank V I then 1 else 0

/-- Evaluate the matrix product backwards. The final basis state fixes
the active label for the diagonal entry of the trace. -/
def transfer (a : E → V) (A : E → I → I → ℂ) (w : V → I → ℂ) (j : I) :
    Finset V → V → List (E × V) → Wave V I
  | seen,x,[] => visit x seen ∅ (w x) (terminal j)
  | seen,x,(e,y)::l => visit x seen (vertices y l) (w x)
      (crossEdge (along a A x e) (transfer a A w j (insert x seen) y l))

def unpaid {K : Type*} [CommMonoid K] (g : V → K) (seen : Finset V) :=
  ∏ v ∈ univ \ seen,g v

omit [DecidableEq E] in
theorem unpaid_step {K : Type*} [CommMonoid K] (g : V → K) (seen : Finset V) (x : V) :
    unpaid g seen=(if x ∈ seen then 1 else g x)*unpaid g (insert x seen) := by
  by_cases h : x ∈ seen
  · simp [h,insert_eq_of_mem h]
  have e : univ \ insert x seen=(univ \ seen).erase x := by
    ext y
    simp only [mem_sdiff,mem_insert,mem_erase,mem_univ]
    tauto
  unfold unpaid
  rw [if_neg h,e,mul_prod_erase _ _ (by simp [h])]

omit [DecidableEq E] in
theorem terminal_mass (j : I) : mass (terminal (V:=V) j)=1 := by
  simp [mass,terminal,ite_and,apply_ite norm,ite_pow]

/-- Squared Euclidean cost of the remaining transfers. No factor for
a stored label appears in this induction. -/
theorem transfer_mass {a b : E → V} {x y : V} {l : List (E × V)} {s : Finset E}
    (h : Trail a b x l y s) {A : E → I → I → ℂ} {w : V → I → ℂ}
    {C : E → ℝ} {D : V → ℝ} (c : ∀ e,‖energyOp (A e)‖≤C e)
    (d : ∀ v i,‖w v i‖≤D v) (j : I) (seen : Finset V)
    (cover : ∀ v,v ∈ seen ∨ v ∈ vertices x l) :
    mass (transfer a A w j seen x l) ≤ (unpaid D seen * ∏ e ∈ s,C e)^2 := by
  induction h generalizing seen with
  | stop x =>
    rw [transfer,prod_empty,mul_one,unpaid_step D seen x,mul_pow]
    have t := visit_mass x seen ∅ (d x) (terminal j)
    rw [terminal_mass,mul_one] at t
    have u : insert x seen=univ := eq_univ_of_forall fun v => by
      simpa [vertices,or_comm] using cover v
    simpa [u,unpaid] using t
  | @step x y z e l s _ n _ ih =>
    have q : ‖energyOp (along a A x e)‖≤C e := by
      unfold along
      split
      · exact c e
      · exact transpose_bound (c e)
    have k : ∀ v,v ∈ insert x seen ∨ v ∈ vertices y l := by
      intro v
      have u := cover v
      rw [vertices_step,mem_insert] at u
      rw [mem_insert]
      tauto
    rw [transfer,prod_insert n,unpaid_step D seen x]
    refine (visit_mass _ _ _ (d x) _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((edge_mass q _).trans (mul_le_mul_of_nonneg_left (ih (insert x seen) k) (sq_nonneg _)))
      (sq_nonneg _)).trans_eq ?_
    ring

end
end EulerSum
end SlabHeat3D
