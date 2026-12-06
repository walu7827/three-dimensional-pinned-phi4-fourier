import SlabHeat3D.GradeParts
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


def symmetricTop (B : Matrix I I ℝ) (k : ℕ) :
    symmetricTensors J k →ₗ[ℂ] (Ph → ℂ) where
  toFun K := energyTop B K.val
  map_add' H K := by funext x; simp [energyTop,mul_add,sum_add_distrib]
  map_smul' c K := by
    funext x
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,energyTop,Pi.smul_apply,
      smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem monomial_symmetric_top (B : Matrix I I ℝ) (a : Fin k → J) :
    ∃ K : symmetricTensors J k,energyTop B K.val=
      fun x => (slotWeight (energyChart B x) a:ℂ) := by
  classical
  let b := fun t => if t=a then (1:ℝ) else 0
  let K : symmetricTensors J k :=
    ⟨fun t => (slotSym b t:ℂ),fun p t => congrArg Complex.ofReal (slot_sym_symmetric b p t)⟩
  refine ⟨K,?_⟩
  funext x
  change (∑ t,(slotWeight (energyChart B x) t:ℂ)*(slotSym b t:ℂ))=_
  have e := energy_slots_sym B b
  rw [show (∑ t,(slotWeight (energyChart B x) t:ℂ)*(slotSym b t:ℂ))=
      (energySlots B (slotSym b) x:ℂ) by simp [energySlots,slotEval,slotPair,mul_comm],e]
  simp [energySlots,slotEval,slotPair,b]

/-- Strip one degree inside the finite polynomial filtration. -/
theorem phase_top_split (A : Matrix I I ℝ) (inv : A*B=1) {f : Ph → ℂ}
    (hf : f ∈ phasePolys n M (k+1)) :
    ∃ K : symmetricTensors J (k+1),f-energyTop B K.val ∈ phasePolys n M k := by
  have h : phasePolys n M (k+1) ≤
      (symmetricTop B (k+1)).range ⊔ phasePolys n M k := by
    apply phase_polys_le_of_slots B A inv
    intro d hd a
    rcases Nat.eq_or_lt_of_le hd with rfl|lt
    · obtain ⟨K,e⟩ := monomial_symmetric_top B a
      exact Submodule.mem_sup_left (show _ ∈ (symmetricTop B (k+1)).range from ⟨K,e⟩)
    · exact Submodule.mem_sup_right (show _ ∈ phasePolys n M k from
        Submodule.subset_span ⟨d,by omega,_,energy_weight_degree B a,rfl⟩)
  obtain ⟨_,⟨K,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp (h hf)
  exact ⟨K,by change energyTop B K.val+p-energyTop B K.val ∈ _; simpa using hp⟩

end
end SlabHeat3D
