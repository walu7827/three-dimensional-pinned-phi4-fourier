import SlabHeat3D.SlabOffsets
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "O" => Offset n M

/-- Translate the row label at the attachment to a cumulant block. -/
def shiftRows (d : O) (A : S → S → ℂ) (p j : S) :=
  ∑ q,if offset p q=d then A q j else 0

theorem shift_rows_at (p q j : S) (A : S → S → ℂ) :
    shiftRows (offset p q) A p j=A q j := by
  simp [shiftRows,(offset_right p).eq_iff]

theorem shift_rows_bound (d : O) (A : S → S → ℂ) :
    ‖energyOp (shiftRows d A)‖≤‖energyOp A‖ := by
  apply energy_op_bound _ (norm_nonneg _)
  intro v
  apply le_trans _ (energy_op_action A v)
  apply Real.sqrt_le_sqrt
  let y := fun q => ∑ j,A q j*v j
  have e (p) : (∑ j,shiftRows d A p j*v j)=∑ q,if offset p q=d then y q else 0 := by
    simp only [shiftRows,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => by by_cases h : offset p q=d <;> simp [h,y]
  unfold cMass
  simp_rw [e,fun p => fiber_norm (offset p) (offset_right p) d y]
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  change (∑ p,if offset p q=d then ‖y q‖^2 else 0)≤‖y q‖^2
  by_cases h : ∃ p,offset p q=d
  · obtain ⟨p,rfl⟩ := h
    have e (i) : offset i q=offset p q ↔ i=p := (offset_left q).eq_iff
    simp [e]
  · push Not at h
    simp [h]

variable {K : Type*} [Fintype K] [DecidableEq K]

def offsets (p : S) (z : K → S) := fun k => offset p (z k)

omit [NeZero M] [Fintype K] [DecidableEq K] in
theorem offsets_injective (p : S) : Function.Injective (offsets (K:=K) p) :=
  fun _ _ h => funext fun k => offset_right p (congrFun h k)

def blockWeight (W : S → (K → S) → ℂ) (d : K → O) (p : S) :=
  ∑ z,if offsets p z=d then W p z else 0

end
end EulerSum
end SlabHeat3D
