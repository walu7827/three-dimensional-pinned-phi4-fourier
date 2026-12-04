import SlabHeat3D.StaticAppell
import SlabHeat3D.RawPartitionGram
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- Unscaled labelled coefficients, before the energy chart and
factorial normalization of R21. -/
def rawAppell (ρ : Measure (Phase n M)) (a : α → J) :=
  appellCoefficient ρ (fun i x => energyChart 1 x (a i)) Finset.univ

def rawAppellGram (ρ : Measure (Phase n M)) (a : α → J) (d : β → J) :=
  ∫ x,rawAppell ρ a x*rawAppell ρ d x ∂ρ

theorem raw_appell_symm (ρ : Measure (Phase n M)) (a : α → J) (d : β → J) :
    rawAppellGram ρ a d=rawAppellGram ρ d a := by
  simp only [rawAppellGram,mul_comm]

def leftLabels (α β : Type*) [Fintype α] : Finset (α ⊕ β) :=
  Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩

include hh

theorem raw_appell_expansion (a : α → J) (d : β → J) :
    Integrable (fun x => rawAppell μ a x*rawAppell μ d x) μ ∧
    rawAppellGram μ a d=∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,
      ∏ b ∈ p.parts,rawCumulant ν g ε v b (Sum.elim a d) h := by
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  letI := static_probability hν hg he v hv hh
  let l : α ↪ α ⊕ β := ⟨Sum.inl,Sum.inl_injective⟩
  let r : β ↪ α ⊕ β := ⟨Sum.inr,Sum.inr_injective⟩
  have left : Finset.univ ∩ leftLabels α β=Finset.univ.map l := by rw [Finset.univ_inter]; rfl
  have right : Finset.univ\leftLabels α β=Finset.univ.map r := by
    ext i
    cases i <;> simp [leftLabels,r]
  have e := static_appell_gram hν hg he hh v hv
    (fun i x => energyChart 1 x (Sum.elim a d i))
    (fun i => (raw_component_test _).growth) (leftLabels α β) Finset.univ
  rw [left,right] at e
  simp_rw [appell_map] at e
  exact e

theorem raw_appell_row (a : α → J) :
    (∑ d : β → J,|rawAppellGram μ a d|)≤rawGramCost ν g (Fintype.card α+Fintype.card β) := by
  simp_rw [(fun d : β → J => (raw_appell_expansion hν hg he hs hh a d).2)]
  have e := raw_crossing_sum hν hg he hs hh (leftLabels α β) Finset.univ
    (fun d : β → J => Sum.elim a d) (by
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      exact ⟨a k,fun _ => rfl⟩)
    (fun _ _ eq => funext fun k => eq (.inr k) (Finset.mem_univ _))
  simpa only [Finset.card_univ,Fintype.card_sum] using e

/-- Both absolute sums after all crossing partitions, for arbitrary
orders including zero and repeated physical coordinates. -/
theorem raw_appell_rows_columns :
    let R := rawGramCost ν g (Fintype.card α+Fintype.card β)
    (∀ a : α → J,(∑ d : β → J,|rawAppellGram μ a d|)≤R) ∧
    (∀ d : β → J,(∑ a : α → J,|rawAppellGram μ a d|)≤R) := by
  refine ⟨raw_appell_row hν hg he hs hh,fun d => ?_⟩
  simp_rw [fun a : α → J => raw_appell_symm μ a d]
  rw [Nat.add_comm (Fintype.card α) (Fintype.card β)]
  exact raw_appell_row hν hg he hs hh d

end
end SlabHeat3D
