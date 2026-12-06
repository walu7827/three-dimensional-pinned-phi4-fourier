import SlabHeat3D.OffsetRows
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "O" => Offset n M

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The majorant is uniform in the central site before summing the offsets.
A bound on the sum with the site fixed would not suffice for R11 §2. -/
def WeightBound (W : S → (K → S) → ℂ) (C : ℝ) : Prop :=
  ∃ D : (K → O) → ℝ,(∀ d p,‖blockWeight W d p‖≤D d) ∧ (∑ d,D d)≤C

theorem offset_weight_bound {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {r : ℕ} (hr : 0<r)
    {W : S → (K → S) → ℂ} {C : ℝ} (cp : 0≤C)
    (h : ∀ p z,‖W p z‖≤C*∏ k,siteTail ν g r p (z k)) :
    WeightBound W (C*tailCost ν g r^(Fintype.card K)) := by
  have t (d : O) : 0≤offsetTail ν g r d := (Real.exp_pos _).le
  refine ⟨fun d => C*∏ k,offsetTail ν g r (d k),?_,?_⟩
  · intro d p
    by_cases e : ∃ z,offsets p z=d
    · obtain ⟨z,rfl⟩ := e
      have b : blockWeight W (offsets p z) p=W p z := by
        simp [blockWeight,(offsets_injective p).eq_iff]
      rw [b]
      simpa only [offsets,offset_tail_eq] using h p z
    · push Not at e
      simpa [blockWeight,e] using mul_nonneg cp (prod_nonneg fun k _ => t (d k))
  · rw [←mul_sum,←Fintype.prod_sum (fun (_ : K) d => offsetTail ν g r d),
      prod_const,card_univ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ => t _) (offset_tail_sum hν hg hr) _) cp

variable {α : Type*} [DecidableEq α]

/-- Pass from the occurrence labels of (58) to the free offsets of one
block. Repeated site values are retained. -/
theorem anchored_weight_bound {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {r : ℕ} (hr : 0<r)
    (s : Finset α) (x : α) (e : K ↪ α) (hx : x ∈ s) (labels : s.erase x=univ.map e)
    (loc : S → (K → S) → α → S) (fixed : ∀ p z,loc p z x=p)
    (free : ∀ p z k,loc p z (e k)=z k) {W : S → (K → S) → ℂ} {C : ℝ} (cp : 0≤C)
    (h : ∀ p z,‖W p z‖≤C*∏ j ∈ s,siteTail ν g r (loc p z x) (loc p z j)) :
    WeightBound W (C*tailCost ν g r^(s.card-1)) := by
  have k : Fintype.card K=s.card-1 := by
    simpa [card_erase_of_mem hx] using (congrArg Finset.card labels).symm
  rw [←k]
  apply offset_weight_bound hν hg hr cp
  intro p z
  have a := h p z
  rw [←mul_prod_erase s _ hx,labels,prod_map] at a
  simpa only [fixed,free,siteTail,slab_distance_self,mul_zero,Real.exp_zero,one_mul] using a

end
end EulerSum
end SlabHeat3D
