import SlabHeat3D.MomentPartitions

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Product of finite labelled moment series. A coefficient uses each
label exactly once. No analytic moment generating function is assumed. -/
def subsetProduct (f g : Finset α → ℝ) (s : Finset α) :=
  ∑ a ∈ s.powerset,f a*g (s\a)

local infixl:70 " ⋆ₛ " => subsetProduct

def emptyCoefficient (s : Finset α) : ℝ := if s=∅ then 1 else 0

theorem subset_product_unit (f : Finset α → ℝ) : f ⋆ₛ emptyCoefficient=f := by
  funext s
  unfold subsetProduct
  rw [Finset.sum_eq_single s]
  · simp [emptyCoefficient]
  · intro b hb h
    have ne : s\b≠∅ := fun e => h (Finset.Subset.antisymm (mem_powerset.mp hb)
      (Finset.sdiff_eq_empty_iff_subset.mp e))
    simp [emptyCoefficient,ne]
  · simp

theorem subset_product_comm (f g : Finset α → ℝ) : f ⋆ₛ g=g ⋆ₛ f := by
  funext s
  unfold subsetProduct
  exact Finset.sum_bij' (fun a _ => s\a) (fun b _ => s\b)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun a h => by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h),mul_comm])

private abbrev PairSet (α : Type*) := Sigma (fun _ : Finset α => Finset α)

private theorem nested_subsets (s : Finset α) (F : Finset α → Finset α → Finset α → ℝ) :
    (∑ u ∈ s.powerset,∑ a ∈ u.powerset,F a (u\a) (s\u))=
      ∑ a ∈ s.powerset,∑ b ∈ (s\a).powerset,F a b ((s\a)\b) := by
  rw [←Finset.sum_sigma s.powerset (fun u => u.powerset)
    (fun x : PairSet α => F x.2 (x.1\x.2) (s\x.1)),
    ←Finset.sum_sigma s.powerset (fun a => (s\a).powerset)
    (fun x : PairSet α => F x.1 x.2 ((s\x.1)\x.2))]
  apply Finset.sum_bij' (fun x _ => (⟨x.2,x.1\x.2⟩ : PairSet α))
    (fun x _ => (⟨x.1 ∪ x.2,x.1⟩ : PairSet α))
  · rintro ⟨u,a⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1,fun i hi => mem_sdiff.mpr
      ⟨h.1 (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨u,a⟩ h
    simp only [mem_sigma,mem_powerset] at h
    dsimp only
    rw [union_comm,sdiff_union_of_subset h.2]
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have e : (a ∪ b)\a=b := by
      ext i
      have t : i ∈ b → i ∉ a := fun hi => (mem_sdiff.mp (h.2 hi)).2
      simp only [mem_sdiff,mem_union]
      tauto
    dsimp only
    rw [e]
  · rintro ⟨u,a⟩ h
    simp only [mem_sigma,mem_powerset] at h
    dsimp only
    congr 1
    ext i
    have t : i ∈ a → i ∈ u := fun hi => h.2 hi
    simp only [mem_sdiff]
    tauto

theorem subset_product_assoc (f g h : Finset α → ℝ) :
    (f ⋆ₛ g) ⋆ₛ h=f ⋆ₛ (g ⋆ₛ h) := by
  funext s
  simpa only [subsetProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc] using
    nested_subsets s (fun a b c => f a*(g b*h c))

end
end SlabHeat3D
