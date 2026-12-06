import SlabHeat3D.GraphReplacement
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
  (a b : E → V) (leg : ∀ e,Option (K (a e)))
  (A : E → Site n M → Site n M → ℂ) (W : ∀ v : V,Site n M → (K v → Site n M) → ℂ)

variable [Nonempty V] (even : AllEven a b univ) (conn : Connected a b)
  {C : E → ℝ} {D : V → ℝ} {ε : ℝ}
  (A' : E → Site n M → Site n M → ℂ)
  (W' : ∀ v : V,Site n M → (K v → Site n M) → ℂ)
  (c : ∀ e,‖energyOp (A e)‖≤C e) (c' : ∀ e,‖energyOp (A' e)‖≤C e)
  (dc : ∀ e,‖energyOp (A' e-A e)‖≤ε*C e)
  (d : ∀ v,WeightBound (W v) (D v)) (d' : ∀ v,WeightBound (W' v) (D v))
  (dd : ∀ v,WeightBound (W' v-W v) (ε*D v))

include even conn c d
include d' dd in
private theorem vertices_difference :
    ‖(blockGraph a b leg A W'-blockGraph a b leg A W)/(slabVolume n M:ℂ)‖≤
      (Fintype.card V:ℝ)*(ε*((∏ v,D v)*∏ e,C e)) := by
  let w := fun (s : Finset V) v => if v ∈ s then W' v else W v
  let f := fun s => blockGraph a b leg A (w s)/(slabVolume n M:ℂ)
  have h (s : Finset V) (x : V) (m : x ∉ s) :
      ‖f (insert x s)-f s‖≤ε*((∏ v,D v)*∏ e,C e) := by
    have e (v) (ne : v≠x) : w (insert x s) v=w s v := by simp [w,ne]
    have q (v) : WeightBound (changeAt x (w (insert x s)) (w s) v)
        (if v=x then ε*D v else D v) := by
      by_cases r : v=x
      · subst v
        simpa [changeAt,w,m] using dd x
      · rw [if_neg r,changeAt,if_neg r]
        by_cases u : v ∈ s
        · simpa [w,u] using d' v
        · simpa [w,u] using d v
    unfold f
    rw [←sub_div,vertex_change a b leg A (w s) (w (insert x s)) x e]
    exact (block_graph_bound a b leg _ _ even conn c q).trans_eq (by rw [prod_charge,mul_assoc])
  simpa [f,w,←sub_div] using replace_sum f _ h univ

include c' dc in
private theorem edges_difference :
    ‖(blockGraph a b leg A' W-blockGraph a b leg A W)/(slabVolume n M:ℂ)‖≤
      (Fintype.card E:ℝ)*(ε*((∏ v,D v)*∏ e,C e)) := by
  let g := fun (s : Finset E) e => if e ∈ s then A' e else A e
  let f := fun s => blockGraph a b leg (g s) W/(slabVolume n M:ℂ)
  have h (s : Finset E) (x : E) (m : x ∉ s) :
      ‖f (insert x s)-f s‖≤ε*((∏ v,D v)*∏ e,C e) := by
    have e (i) (ne : i≠x) : g (insert x s) i=g s i := by simp [g,ne]
    have q (i) : ‖energyOp (changeAt x (g (insert x s)) (g s) i)‖≤
        (if i=x then ε*C i else C i) := by
      by_cases r : i=x
      · subst i
        simpa [changeAt,g,m] using dc x
      · rw [if_neg r,changeAt,if_neg r]
        by_cases u : i ∈ s
        · simpa [g,u] using c' i
        · simpa [g,u] using c i
    unfold f
    rw [←sub_div,edge_change a b leg (g s) W (g (insert x s)) x e]
    exact (block_graph_bound a b leg _ _ even conn q d).trans_eq (by rw [prod_charge,mul_left_comm])
  simpa [f,g,←sub_div] using replace_sum f _ h univ

include c' dc d' dd in
/-- R14 (120) for one connected partition graph. Change each vertex
weight and each edge once. A single small factor survives the full sum. -/
theorem block_graph_difference :
    ‖(blockGraph a b leg A' W'-blockGraph a b leg A W)/(slabVolume n M:ℂ)‖≤
      ((Fintype.card V:ℝ)+Fintype.card E)*(ε*((∏ v,D v)*∏ e,C e)) := by
  have u := vertices_difference a b leg A' W even conn W' c' d d' dd
  have v := edges_difference a b leg A W even conn A' c c' dc d
  rw [add_mul]
  refine le_trans ?_ ((norm_add_le _ _).trans (add_le_add u v))
  rw [←add_div,sub_add_sub_cancel]

end
end EulerSum
end SlabHeat3D
