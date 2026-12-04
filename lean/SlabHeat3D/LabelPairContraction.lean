import SlabHeat3D.CrossLog
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]
local infixl:70 " ⋆ₛ " => subsetProduct

def takeLabel (i : α) (f : Finset α → ℝ) (s : Finset α) :=
  if i ∈ s then f (s.erase i) else 0

theorem take_label_product (i : α) (f g : Finset α → ℝ) :
    takeLabel i f ⋆ₛ g=takeLabel i (f ⋆ₛ g) := by
  funext s
  by_cases hi : i ∈ s
  · rw [takeLabel,if_pos hi,subsetProduct,←insert_erase hi,Finset.sum_powerset_insert
      (notMem_erase i s),insert_erase hi]
    have z : (∑ t ∈ (s.erase i).powerset,takeLabel i f t*g (s\t))=0 := by
      exact Finset.sum_eq_zero (fun t ht => by
        simp [takeLabel,show i ∉ t from fun h => notMem_erase _ _ (mem_powerset.mp ht h)])
    rw [z,zero_add,subsetProduct]
    apply Finset.sum_congr rfl
    intro t ht
    have e : i ∉ t := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
    have d : s\insert i t=s.erase i\t := by
      ext; simp only [mem_sdiff,mem_insert,mem_erase]; tauto
    simp [takeLabel,e,d]
  rw [takeLabel,if_neg hi,subsetProduct]
  exact Finset.sum_eq_zero (fun t ht => by
    simp [takeLabel,show i ∉ t from fun h => hi (mem_powerset.mp ht h)])

variable [Fintype α]

/-- Pair the marked occurrence with one other occurrence, retaining
the remaining labelled coefficient. The two labels must differ. -/
def pairContract (i : α) (w : α → ℝ) (f : Finset α → ℝ) (s : Finset α) :=
  ∑ j,w j*takeLabel i (takeLabel j f) s

theorem pair_contract_value (i : α) (w : α → ℝ) (f : Finset α → ℝ) (s : Finset α) :
    pairContract i w f s=if i ∈ s then ∑ j ∈ s.erase i,w j*f ((s.erase i).erase j) else 0 := by
  by_cases hi : i ∈ s
  · simp only [pairContract,takeLabel,if_pos hi]
    rw [←Finset.sum_subset (Finset.subset_univ (s.erase i)) (by
      intro j _ hj; simp [hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [hj])
  simp [pairContract,takeLabel,hi]

theorem pair_contract_product (i : α) (w : α → ℝ) (f g : Finset α → ℝ) :
    pairContract i w f ⋆ₛ g=pairContract i w (f ⋆ₛ g) := by
  funext s
  rw [subsetProduct]
  simp only [pairContract,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,←take_label_product j,←take_label_product i,subsetProduct]

theorem pair_contract_sub (i : α) (w u : α → ℝ) (f : Finset α → ℝ) :
    pairContract i w f-pairContract i u f=pairContract i (fun j => w j-u j) f := by
  funext s
  simp only [Pi.sub_apply,pairContract,sub_mul,Finset.sum_sub_distrib]

end
end SlabHeat3D
