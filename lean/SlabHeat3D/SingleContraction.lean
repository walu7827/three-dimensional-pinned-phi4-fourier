import SlabHeat3D.LabelPairContraction
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {α : Type*} [DecidableEq α]
local infixl:70 " ⋆ₛ " => subsetProduct

def contractOne (w : α → ℝ) (f : Finset α → ℝ) (s : Finset α) :=
  ∑ j ∈ s,w j*f (s.erase j)

theorem contract_one_product [Fintype α] (w : α → ℝ) (f g : Finset α → ℝ) :
    contractOne w f ⋆ₛ g=contractOne w (f ⋆ₛ g) := by
  have e (m : Finset α → ℝ) (s : Finset α) :
      contractOne w m s=∑ j,w j*takeLabel j m s := by
    rw [←sum_subset (subset_univ s) (fun j _ hj => by simp [takeLabel,hj])]
    exact sum_congr rfl (fun j hj => by simp [takeLabel,hj])
  funext s
  rw [subsetProduct]
  simp_rw [e,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,←take_label_product]
  rfl

/-- In a connected Gaussian block, each of the d marked legs must
take a distinct external label. Repeated coordinates still count. -/
def connectedLegs (w : α → ℝ) (d : ℕ) (s : Finset α) : ℝ :=
  if s.card=d then (d.factorial:ℝ)*∏ i ∈ s,w i else 0

theorem connected_legs_zero (w : α → ℝ) : connectedLegs w 0=emptyCoefficient := by
  funext s
  by_cases h : s=∅ <;> simp [connectedLegs,emptyCoefficient,h]

theorem connected_legs_succ (w : α → ℝ) (d : ℕ) :
    contractOne w (connectedLegs w d)=connectedLegs w (d+1) := by
  funext s
  by_cases hs : s.card=d+1
  · have e (j : α) (hj : j ∈ s) :
        w j*connectedLegs w d (s.erase j)=(d.factorial:ℝ)*∏ i ∈ s,w i := by
      rw [connectedLegs,card_erase_of_mem hj,hs,Nat.add_sub_cancel,if_pos rfl,
        mul_left_comm,Finset.mul_prod_erase _ _ hj]
    rw [contractOne,sum_congr rfl e,sum_const,nsmul_eq_mul,connectedLegs,if_pos hs,hs,Nat.factorial_succ]
    push_cast
    ring
  rw [connectedLegs,if_neg hs,contractOne]
  apply sum_eq_zero
  intro j hj
  have p := card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
  rw [connectedLegs,if_neg (by rw [card_erase_of_mem hj]; omega),mul_zero]

end
end SlabHeat3D
