import SlabHeat3D.Cross198Split
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "v₀" => hartreeProfile n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "μ" => staticLaw ν g ε v₀
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a
local notation "W" => Set.Icc (0:ℝ) 1

local notation "A" => leftLabels (Fin k) (Fin 6)
def entry198 (a : Fin k → J) (d : Fin 6 → J) (s : Finset (Fin k)) (t : Finset (Fin 6)) :=
  energyAppellGram U ρ (a ∘ outsideLegs s) (d ∘ outsideLegs t)*
    ((-6:ℝ)*∑ i : I,siteProduct U⁻¹ i a s*siteProduct U⁻¹ i d t)

/-- A single four-point insertion has to leave equally many labels
on both sides. For every lower output degree the only possibility is
one output and three input labels, hence output degree four. -/
theorem select198 (hk : k<6) (a : Fin k → J) (d : Fin 6 → J) :
    (∑ q ∈ crossingPartitions A univ,∑ b ∈ q.parts,
      (∏ c ∈ q.parts.erase b,jointCumulant ρ (Y ∘ Sum.elim a d) c)*
        vertexEntry p hg he hs (Sum.elim a d) b)=
    if k=4 then ∑ s ∈ powersetCard 1 univ,∑ t ∈ powersetCard 3 univ,
      entry198 p hg he hs a d s t else 0 := by
  rw [split198]
  have each (s : Finset (Fin k)) (t : Finset (Fin 6)) :
      (if s.Nonempty ∧ t.Nonempty then
        energyAppellGram U ρ (a ∘ outsideLegs s) (d ∘ outsideLegs t)*
          vertexEntry p hg he hs (Sum.elim a d) (s.disjSum t) else 0)=
      if k=4 then if s.card=1 then if t.card=3 then entry198 p hg he hs a d s t
        else 0 else 0 else 0 := by
    rw [vertexEntry,card_disjSum]
    have u : s.card≤k := by simpa using card_le_univ s
    have w : t.card≤6 := by simpa using card_le_univ t
    simp only [←card_pos]
    by_cases e : k=4 ∧ s.card=1 ∧ t.card=3
    · simp only [e.1,e.2.1,e.2.2,prod_disjSum,Sum.elim_inl,Sum.elim_inr,
        entry198,siteProduct]
      norm_num
    have z : (if k=4 then if s.card=1 then if t.card=3 then entry198 p hg he hs a d s t
        else 0 else 0 else 0)=0 := by split_ifs <;> first | rfl | omega
    rw [z]
    split_ifs <;> first | rfl | exact mul_zero _ | rw [harmonic_unequal_entry p hg he hs _ _ (by omega),zero_mul]
  simp_rw [outside198,each]
  by_cases h : k=4
  · simp only [if_pos h,powersetCard_eq_filter,powerset_univ,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases b : s.card=1 <;> simp [b]
  simp [h]

theorem slope198 (hk : k<6) (a : Fin k → J) (d : Fin 6 → J) :
    HasDerivWithinAt (fun t => energyAppellGram U (μ t) a d)
      (ε*(if k=4 then ∑ s ∈ powersetCard 1 univ,∑ t ∈ powersetCard 3 univ,
        entry198 p hg he hs a d s t else 0)) W 0 := by
  let z := Sum.elim a d
  have e (t : ℝ) (ht : t ∈ W) : energyAppellGram U (μ t) a d=
      ∑ q ∈ crossingPartitions A univ,∏ b ∈ q.parts,jointCumulant (μ t) (Y ∘ z) b := by
    have hv : ∀ i,0≤v₀ i := fun i => ((physical_hartree_self_consistent p hg he hs).1 i).1.le
    letI := static_probability p hg he v₀ hv ht
    have b := (static_appell_gram p hg he ht v₀ hv (Y ∘ z)
      (fun i => (energy_chart_linear_poly U (z i)).temperate) A univ).2
    rw [univ_inter,show univ\A=univ.map ⟨Sum.inr,Sum.inr_injective⟩ by
      ext i; cases i <;> simp [leftLabels]] at b
    unfold leftLabels at b
    simp_rw [appell_map] at b
    exact b
  rw [←select198 p hg he hs hk]
  exact (energy_crossing_slope p hg he hs z A univ).congr e (e 0 (by simp))

end
end SlabHeat3D.EulerSum
