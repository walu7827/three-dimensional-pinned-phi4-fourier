import SlabHeat3D.OffsetExpansion
import SlabHeat3D.CumulantOffsets
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "O" => Offset n M

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
  (a b : E → V) (leg : ∀ e,Option (K (a e)))
  (A : E → Site n M → Site n M → ℂ) (W : ∀ v : V,Site n M → (K v → Site n M) → ℂ)

/-- R14 (120), after fixing the finite component choices. Each higher
block pays its summed offset majorant once. The edge matrices remain
inside the signed graph sum until the single trace has been bounded. -/
theorem block_graph_bound [Nonempty V] (even : AllEven a b univ) (conn : Connected a b)
    {C : E → ℝ} {D : V → ℝ} (c : ∀ e,‖energyOp (A e)‖≤C e)
    (d : ∀ v,WeightBound (W v) (D v)) :
    ‖blockGraph a b leg A W / (slabVolume n M : ℂ)‖ ≤ (∏ v,D v)*∏ e,C e := by
  unfold WeightBound at d
  choose bnd row cost using d
  have nn (v) (t) : 0≤bnd v t := (norm_nonneg _).trans (row v t 0)
  have h (t : ∀ v,K v → O) (e) : ‖energyOp (offsetMatrix a leg A t e)‖≤C e := by
    unfold offsetMatrix
    cases leg e with
    | none => exact c e
    | some k => exact (shift_rows_bound _ _).trans (c e)
  rw [block_graph_expansion,sum_div]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ =>
    slab_graph_bound even conn (h t) (fun v => row v (t v)))).trans ?_)
  rw [←sum_mul,←Fintype.prod_sum bnd]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun v _ => sum_nonneg fun t _ => nn v t) (fun v _ => cost v))
    (prod_nonneg fun e _ => (norm_nonneg _).trans (c e))

end
end EulerSum
end SlabHeat3D
