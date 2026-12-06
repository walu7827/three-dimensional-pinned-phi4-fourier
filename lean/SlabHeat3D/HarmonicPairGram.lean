import SlabHeat3D.HarmonicMoments
import SlabHeat3D.PairSlotRemoval
import SlabHeat3D.PairedAppell
import SlabHeat3D.DegreeGramTaylor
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
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α]
local notation "Y" => fun (j : J) (x : Ph) => energyChart U x j

theorem harmonic_gram_pair (a : Fin (k+1) → J) (d : Fin (l+1) → J) :
    energyAppellGram U ρ a d=∑ j : Fin (l+1),
      (if d j=a 0 then 1 else 0)*energyAppellGram U ρ (slotTail a) (d ∘ pairedTail j) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  let p : Fin (k+1) ↪ Fin (k+1) ⊕ Fin (l+1) := ⟨Sum.inl,Sum.inl_injective⟩
  let q : Fin (l+1) ↪ Fin (k+1) ⊕ Fin (l+1) := ⟨Sum.inr,Sum.inr_injective⟩
  let z := Sum.elim a d
  have dis : Disjoint (univ.map p) (univ.map q) := by
    simp [disjoint_left,mem_map,p,q]
  have e := paired_appell_integral ρ (Y ∘ z) (harmonic_label_integrable hν hg he hs z)
    _ _ dis (mem_map.mpr ⟨0,mem_univ _,rfl⟩ : p 0 ∈ univ.map p) _
    (harmonic_moment_pair hν hg he hs z (p 0))
  rw [Finset.sum_map] at e
  simp_rw [←Finset.map_erase,←paired_tail_map,appell_map] at e
  rw [←paired_tail_zero a]
  exact e

theorem harmonic_empty_appell (a : Fin 0 → J) (x : Ph) : energyAppell U ρ a x=1 := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have e := congrFun (appell_normalization ρ (Y ∘ a) x) ∅
  rw [subset_product_empty] at e
  simpa [energyAppell,Function.comp_def,labelMoment,labelProduct] using e

theorem harmonic_row_step (a : Fin (k+1) → J) (K : SlotArray J (l+1)) (hk : SlotSymmetric K) :
    (∑ d,energyAppellGram U ρ a d*K d)=
      ((l:ℝ)+1)*∑ t,energyAppellGram U ρ (slotTail a) t*K (slotCons (a 0) t) := by
  simp_rw [harmonic_gram_pair,Finset.sum_mul]
  rw [sum_comm]
  simp_rw [paired_tail_sum _ _ K hk (energyAppellGram U ρ (slotTail a) (l:=l))]
  simp

end
end SlabHeat3D
