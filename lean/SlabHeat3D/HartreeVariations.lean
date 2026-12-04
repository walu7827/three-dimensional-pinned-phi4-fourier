import SlabHeat3D.CumulantLabels
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c
variable {α : Type*} [DecidableEq α]

/-- Keep the original labels and two separate copies of the slab.
This retains the diagonal terms of the double sum. -/
def withInsertions (c : Conf) (F : α → Ph → ℝ) : (α ⊕ (I ⊕ I)) → Ph → ℝ :=
  Sum.elim F (Sum.elim (quarticInsertion c) (quarticInsertion c))

def originalLabels (ι : Type*) (s : Finset α) : Finset (α ⊕ (ι ⊕ ι)) :=
  s.map ⟨Sum.inl,Sum.inl_injective⟩

variable (hs : 3*ε<ν^4)
local notation "v" => hartreeProfile n M hν hg he hs

/-- R7 (58) and its second application on the very same Hartree-to-Gibbs
path. The original labels can carry repeated observables of arbitrary rank. -/
theorem hartree_cumulant_variations (s : Finset α) (hne : s.Nonempty)
    (F : α → Ph → ℝ) (hf : ∀ i,TG (F i)) :
    let ρ := staticLaw ν g ε v
    let A := originalLabels (I) s
    let κ := fun t => jointCumulant (ρ t) (withInsertions v F)
    let z : I → α ⊕ (I ⊕ I) := fun i : I => Sum.inr (Sum.inl i)
    let y : I → α ⊕ (I ⊕ I) := fun i : I => Sum.inr (Sum.inr i)
    let d := fun t => -ε*∑ i,κ t (insert (z i) A)
    ρ 0=referenceGibbs (hartreeEnergyRoot n M hν hg he hs) ∧
    ρ 1=G ∧
    ∀ t ∈ J₀,HasDerivWithinAt (fun u => jointCumulant (ρ u) F s) (d t) J₀ t ∧
      HasDerivWithinAt d (ε^2*∑ i,∑ j,κ t (insert (y j) (insert (z i) A))) J₀ t := by
  intro ρ A κ z y d
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  have hw : ∀ i,TG (withInsertions v F i) := by
    rintro (i|i|i)
    · exact hf i
    · exact insertion_growth v i
    · exact insertion_growth v i
  have eq (t : ℝ) (ht : t ∈ J₀) : jointCumulant (ρ t) F s=κ t A := by
    letI : IsProbabilityMeasure (ρ t) := static_probability hν hg he v hv ht
    exact (joint_cumulant_map ⟨Sum.inl,Sum.inl_injective⟩ (ρ t) (withInsertions v F) hne).symm
  refine ⟨static_law_harmonic hν hg he hs,static_law_actual _ _ _ _,?_⟩
  intro t ht
  have ha : A.Nonempty := hne.map
  have first := static_cumulant_deriv hν hg he v hv ht ha _ hw z
    (by simp [z,A,originalLabels]) (fun _ => rfl)
  exact ⟨first.congr eq (eq t ht),
    static_cumulant_second hν hg he v hv ht _ hw z y
      (by simp [z,y,A,originalLabels]) (fun _ => rfl)⟩


end
end SlabHeat3D
