import SlabHeat3D.InputPairBound
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

/-- Edges are indexed separately. Equal endpoints and parallel edges
are allowed in the contractions of R14 (120). -/
def Joins (a b : E → V) (e : E) (x y : V) : Prop :=
  (a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x)

def degree (a b : E → V) (s : Finset E) (v : V) : ℕ :=
  ∑ e ∈ s, ((if a e=v then 1 else 0)+(if b e=v then 1 else 0))

def AllEven (a b : E → V) (s : Finset E) : Prop :=
  ∀ v, Even (degree a b s v)

/-- No nonempty proper set of vertices is closed under crossing an edge. -/
def Connected (a b : E → V) : Prop :=
  ∀ t : Finset V,t.Nonempty → (∀ e,a e ∈ t ↔ b e ∈ t) → ∀ v,v ∈ t

inductive Trail (a b : E → V) : V → List (E × V) → V → Finset E → Prop
  | stop (x) : Trail a b x [] x ∅
  | step {x y z e l s} : Joins a b e x y → e ∉ s → Trail a b y l z s →
      Trail a b x ((e,y)::l) z (insert e s)

def vertices (x : V) (l : List (E × V)) : Finset V :=
  insert x (l.map Prod.snd).toFinset

omit [DecidableEq E] in
theorem vertices_step (x y : V) (e : E) (l : List (E × V)) :
    vertices x ((e,y)::l)=insert x (vertices y l) := by simp [vertices]

variable {a b : E → V} {x y z : V} {l k : List (E × V)} {s t : Finset E}

theorem Trail.ends_mem (h : Trail a b x l y s) :
    ∀ e ∈ s,a e ∈ vertices x l ∧ b e ∈ vertices x l := by
  induction h with
  | stop => simp
  | @step x y z e l s j _ _ ih =>
    intro d hd
    rw [vertices_step]
    rcases mem_insert.mp hd with rfl|m
    · have v : y ∈ vertices y l := mem_insert_self ..
      rcases j with ⟨f,g⟩|⟨f,g⟩ <;> simp [f,g,v]
    · exact ⟨mem_insert_of_mem (ih d m).1,mem_insert_of_mem (ih d m).2⟩

omit [DecidableEq V] in
theorem Trail.join (h : Trail a b x l y s) (q : Trail a b y k z t) (d : Disjoint s t) :
    Trail a b x (l++k) z (s ∪ t) := by
  induction h with
  | stop => simpa using q
  | @step x y w e l s j m _ ih =>
    obtain ⟨n,r⟩ := disjoint_insert_left.mp d
    rw [insert_union,List.cons_append]
    exact .step j (by simp [m,n]) (ih q r)

theorem Trail.splice (h : Trail a b x l y s) (v : z ∈ vertices x l)
    (q : Trail a b z k z t) (d : Disjoint s t) :
    ∃ l',Trail a b x l' y (s ∪ t) := by
  induction h with
  | stop x =>
    have e : z=x := by simpa [vertices] using v
    subst z
    exact ⟨k,by simpa using q⟩
  | @step x y w e l s j m h ih =>
    rw [vertices_step] at v
    rcases mem_insert.mp v with rfl|v
    · rw [union_comm]
      exact ⟨_,q.join (.step j m h) d.symm⟩
    · obtain ⟨n,r⟩ := disjoint_insert_left.mp d
      obtain ⟨l',u⟩ := ih v r
      rw [insert_union]
      exact ⟨_,.step j (by simp [m,n]) u⟩

end
end EulerSum
end SlabHeat3D
