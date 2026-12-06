import SlabHeat3D.PhaseFiltration
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L

variable (B : Matrix (Site n M) (Site n M) ℝ) (m : Measure (Phase n M))
local notation "Y" => fun (i : J) (x : Ph) => energyChart B x i

theorem energy_appell_subset_poly (a : Fin k → J) (s : Finset (Fin k)) (h : s.card≤L) :
    (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ)) ∈ phasePolys n M L := by
  let c := reciprocalMoment (labelMoment m (Y ∘ a))
  have e : (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ))=
      ∑ b ∈ s.powerset,(c (s\b):ℂ) • (fun x => (labelProduct (Y ∘ a) x b:ℂ)) := by
    funext x
    simp only [appellCoefficient,subsetProduct,Complex.ofReal_sum,Complex.ofReal_mul,
      sum_apply,Pi.smul_apply,smul_eq_mul,c,mul_comm]
  rw [e]
  refine Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨b.card,(card_le_card (mem_powerset.mp hb)).trans h,_,energy_subset_poly B a b,rfl⟩

theorem normalized_appell_poly (a : T) :
    (fun x => (normalizedAppell B m a x:ℂ)) ∈ phasePolys n M L := by
  have e := energy_appell_subset_poly B m a.2 univ (L:=L) (by simpa using Nat.le_of_lt_succ a.1.isLt)
  change (fun x => (energyAppell B m a.2 x:ℂ)) ∈ phasePolys n M L at e
  simpa only [normalizedAppell,div_eq_inv_mul,Complex.ofReal_mul,Pi.smul_def,smul_eq_mul] using
    (phasePolys n M L).smul_mem (((Real.sqrt (a.1.val.factorial:ℝ))⁻¹:ℝ):ℂ) e

variable [IsProbabilityMeasure m]

/-- R15 generating identity in degree k. Each subset is kept separately. -/
theorem energy_slot_from_appell (a : Fin k → J) :
    (fun x => (slotWeight (energyChart B x) a:ℂ))=
      ∑ s : Finset (Fin k),(labelMoment m (Y ∘ a) (univ\s):ℂ) •
        (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ)) := by
  funext x
  have e := congrFun (appell_normalization m (Y ∘ a) x) univ
  change (labelProduct (Y ∘ a) x univ:ℂ)=_
  rw [←e,subsetProduct]
  simp only [powerset_univ,Complex.ofReal_sum,Complex.ofReal_mul,sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem energy_appell_leading (a : Fin (L+1) → J) :
    (fun x => (energyAppell B m a x:ℂ)-(slotWeight (energyChart B x) a:ℂ)) ∈
      phasePolys n M L := by
  let c := fun s : Finset (Fin (L+1)) => (labelMoment m (Y ∘ a) (univ\s):ℂ) •
    (fun x => (appellCoefficient m (Y ∘ a) s x:ℂ))
  have top : c univ=(fun x => (energyAppell B m a x:ℂ)) := by
    simp [c,labelMoment,energyAppell,Function.comp_def]
  have e := energy_slot_from_appell B m a
  rw [←add_sum_erase univ c (mem_univ univ),top] at e
  change ((fun x => (energyAppell B m a x:ℂ))-(fun x => (slotWeight (energyChart B x) a:ℂ))) ∈ _
  rw [e,sub_add_cancel_left]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro s hs
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,(mem_erase.mp hs).1⟩)
  simp only [card_univ,Fintype.card_fin] at lt
  exact Submodule.smul_mem _ _ (energy_appell_subset_poly B m a s (by omega))

end
end SlabHeat3D
