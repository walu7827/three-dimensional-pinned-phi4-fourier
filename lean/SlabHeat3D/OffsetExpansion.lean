import SlabHeat3D.OffsetWeight
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "O" => Offset n M


variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
  (a b : E → V) (leg : ∀ e,Option (K (a e)))
  (A : E → Site n M → Site n M → ℂ) (W : ∀ v : V,Site n M → (K v → Site n M) → ℂ)

/-- Each higher block is anchored at its first occurrence. An outgoing
edge reads that site or one of its other legs. Ordinary vertices have
no free legs. Matrix orientation is chosen before the Euler traversal. -/
def blockGraph :=
  ∑ f : V → S,∑ z : ∀ v,K v → S,
    (∏ v,W v (f v) (z v)) * ∏ e,A e
      ((leg e).elim (f (a e)) (z (a e))) (f (b e))

def offsetMatrix (d : ∀ v,K v → O) (e : E) :=
  (leg e).elim (A e) (fun k => shiftRows (d (a e) k) (A e))

def blockOffsets (f : V → S) (z : ∀ v,K v → S) : ∀ v,K v → O :=
  fun v => offsets (f v) (z v)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)] in
private theorem offset_matrix_at (f : V → S) (z : ∀ v,K v → S) (e : E) :
    offsetMatrix a leg A (blockOffsets f z) e (f (a e)) (f (b e))=
      A e ((leg e).elim (f (a e)) (z (a e))) (f (b e)) := by
  unfold offsetMatrix
  cases leg e with
  | none => rfl
  | some k => exact shift_rows_at (f (a e)) (z (a e) k) (f (b e)) (A e)

private theorem weight_product (f : V → S) (d : ∀ v,K v → O) :
    (∏ v,blockWeight (W v) (d v) (f v))=
      ∑ z : ∀ v,K v → S,if blockOffsets f z=d then ∏ v,W v (f v) (z v) else 0 := by
  unfold blockWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [Fintype.prod_ite_zero]
  exact if_congr (show (∀ v,offsets (f v) (z v)=d v) ↔ blockOffsets f z=d from
    ⟨fun h => funext h,fun h v => congrFun h v⟩) rfl rfl

omit [DecidableEq E] in
/-- R11 §2 inside R14 (120). Resolve all relative positions exactly
before applying the signed graph bound. There is no normal wrap. -/
theorem block_graph_expansion :
    blockGraph a b leg A W =
      ∑ d : ∀ v,K v → O, graphSum a b (offsetMatrix a leg A d)
        (fun v => blockWeight (W v) (d v)) := by
  unfold blockGraph graphSum
  rw [sum_comm (s:=univ (α:=∀ v,K v → O))]
  apply sum_congr rfl
  intro f _
  simp_rw [weight_product W f,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ (α:=∀ v,K v → O))]
  apply sum_congr rfl
  intro z _
  simp only [sum_ite_eq,mem_univ,if_true,edgeWeight,offset_matrix_at]

end
end EulerSum
end SlabHeat3D
