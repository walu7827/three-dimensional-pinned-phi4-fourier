import SlabHeat3D.EnergyVertexDerivative
import SlabHeat3D.SplitCrossingVertex
import SlabHeat3D.OrthogonalDegreeBudget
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

local notation "W" => Set.Icc (0:ℝ) 1
local notation "μ" => staticLaw ν g ε v
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin k)
local notation "Q" => topColumns J k
local notation "Pairs" => Finset.powersetCard 2 (univ : Finset (Fin k))

theorem harmonic_unequal_entry (a : Fin k → J) (d : Fin l → J) (ne : k≠l) :
    energyAppellGram U ρ a d=0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact (ne rfl).elim
    | succ l => exact harmonic_empty_cross hν hg he hs a d
  | succ k ih =>
    cases l with
    | zero => simpa only [energyAppellGram,mul_comm] using harmonic_empty_cross hν hg he hs d a
    | succ l =>
      rw [harmonic_gram_pair]
      exact sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (ih _ _ (by omega)))

theorem outside_crossing_gram (a d : Fin k → J) (s t : Finset (Fin k)) :
    (∑ p ∈ crossingPartitions A (univ\s.disjSum t),
      ∏ q ∈ p.parts,jointCumulant ρ (Y ∘ Sum.elim a d) q)=
      energyAppellGram U ρ (a ∘ outsideLegs s) (d ∘ outsideLegs t) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  let z := Sum.elim a d
  have h := (appell_gram_expansion ρ (Y ∘ z) (harmonic_label_integrable hν hg he hs z)
    A (univ\s.disjSum t)).2
  rw [(split_complement s t).1,(split_complement s t).2] at h
  have e (u : Finset (Fin k)) (F : Fin k → Ph → ℝ) (x : Ph) :
      appellCoefficient ρ F uᶜ x=appellCoefficient ρ (F ∘ outsideLegs u) univ x := by
    have b := appell_map ρ F (outsideLegs u) univ x
    rw [outside_legs_map] at b
    exact b
  simp_rw [appell_map,e] at h
  exact h.symm

def siteProduct (B : Matrix I I ℝ) (i : I) (a : Fin k → J) (s : Finset (Fin k)) :=
  ∏ j ∈ s,chartEntry B (.inl i) (a j)

def twoPairEntry (a d : Fin k → J) (s t : Finset (Fin k)) :=
  energyAppellGram U ρ (a ∘ outsideLegs s) (d ∘ outsideLegs t)*
    ((-6:ℝ)*∑ i : I,siteProduct U⁻¹ i a s*siteProduct U⁻¹ i d t)

/-- After deleting the inserted block, the remaining harmonic Gram
vanishes between different degrees. Together with four external
legs this forces exactly two labels from each slot. -/
theorem two_pair_selection (a d : Fin k → J) :
    (∑ p ∈ crossingPartitions A univ,∑ b ∈ p.parts,
      (∏ q ∈ p.parts.erase b,jointCumulant ρ (Y ∘ Sum.elim a d) q)*
        vertexEntry hν hg he hs (Sum.elim a d) b)=
      ∑ s ∈ Pairs,∑ t ∈ Pairs,twoPairEntry hν hg he hs a d s t := by
  rw [split_crossing_vertex]
  simp_rw [powersetCard_eq_filter,powerset_univ,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [show (if s.card=2 then ∑ t : Finset (Fin k),if t.card=2 then twoPairEntry hν hg he hs a d s t else 0 else 0)=
      ∑ t : Finset (Fin k),if s.card=2 then if t.card=2 then twoPairEntry hν hg he hs a d s t else 0 else 0 by by_cases h : s.card=2 <;> simp [h]]
  apply sum_congr rfl
  intro t _
  rw [outside_crossing_gram,vertexEntry,card_disjSum]
  have u : s.card≤k := by simpa using card_le_univ s
  have w : t.card≤k := by simpa using card_le_univ t
  by_cases e : s.card=2 ∧ t.card=2
  · obtain ⟨p,q⟩ := e
    have sp := card_pos.mp (show 0<s.card by omega)
    have tp := card_pos.mp (show 0<t.card by omega)
    simp only [sp,tp,true_and,if_true,p,q,prod_disjSum,Sum.elim_inl,Sum.elim_inr]
    rfl
  have z : (if s.card=2 then if t.card=2 then twoPairEntry hν hg he hs a d s t else 0 else 0)=0 := by
    split_ifs <;> first | rfl | omega
  rw [z]
  by_cases h : s.card+t.card=4
  · rw [harmonic_unequal_entry hν hg he hs _ _ (by omega)]
    simp
  simp [h]

end
end SlabHeat3D
