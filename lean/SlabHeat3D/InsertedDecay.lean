import SlabHeat3D.AnchoredSum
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
local notation "Conf" => Field n M
variable {α : Type*} [DecidableEq α]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "J₀" => Set.Icc (0:ℝ) 1
variable {h : ℝ} (hh : h ∈ J₀)
variable {D : ℝ} (hd : 0≤D)
variable (loc : α → Site n M) (F : α → Phase n M → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
variable (s : Finset α) {x : α} (hx : x ∈ s)

/-- The summands of R7 (58), before multiplying by the coupling. -/
def insertedOnce (c : Conf) (m : Measure (Phase n M)) (F : α → Phase n M → ℝ) (s : Finset α) (i : I) :=
  jointCumulant m (withInsertions c F) (insert (Sum.inr (Sum.inl i)) (originalLabels (I) s))

def insertedTwice (c : Conf) (m : Measure (Phase n M)) (F : α → Phase n M → ℝ) (s : Finset α) (i j : I) :=
  jointCumulant m (withInsertions c F)
    (insert (Sum.inr (Sum.inr j)) (insert (Sum.inr (Sum.inl i)) (originalLabels (I) s)))

include hf hx in
theorem inserted_derivatives :
    let d := fun t => -ε*∑ i,insertedOnce v (ρ t) F s i
    ∀ t ∈ J₀,HasDerivWithinAt (fun u => jointCumulant (ρ u) F s) (d t) J₀ t ∧
      HasDerivWithinAt d (ε^2*∑ i,∑ j,insertedTwice v (ρ t) F s i j) J₀ t :=
  (hartree_cumulant_variations hν hg he hs s ⟨x,hx⟩ F (fun i => (hf i).growth)).2.2

variable (flow : GradientCovarianceBound ν g
  (staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))
local notation "E" => max D (1+6*(1/ν^2))

include hh hd hf hx flow

theorem inserted_once_decay (i : I) :
    let r := s.card+1
    |insertedOnce v (ρ h) F s i|≤
      rankPrefactor ν g E r*(∏ j ∈ s,siteTail ν g r (loc x) (loc j))*siteTail ν g r (loc x) i := by
  let z : α ⊕ (I ⊕ I) := Sum.inr (Sum.inl i)
  have hv : ∀ l,0≤v l := fun l => ((physical_hartree_self_consistent hν hg he hs).1 l).1.le
  have t := anchored_rank_decay hν hg he v hv hh
    (hd.trans (le_max_left D (1+6*(1/ν^2)))) _ _ (with_insertions_test hν hg he hs loc F hf)
    (insert z (originalLabels (I) s)) flow
    (x:=Sum.inl x) (y:=z) (by simp [z,originalLabels,hx]) (by simp) (by simp [z])
  simp [z,originalLabels,Finset.prod_insert,Finset.card_insert_of_notMem,Finset.prod_map] at t
  unfold insertedOnce
  simp [originalLabels,siteTail]
  apply t.trans_eq
  ring

theorem inserted_twice_decay (i j : I) :
    let r := s.card+2
    |insertedTwice v (ρ h) F s i j|≤
      rankPrefactor ν g E r*(∏ l ∈ s,siteTail ν g r (loc x) (loc l))*
        siteTail ν g r (loc x) i*siteTail ν g r (loc x) j := by
  let z : α ⊕ (I ⊕ I) := Sum.inr (Sum.inl i)
  let y : α ⊕ (I ⊕ I) := Sum.inr (Sum.inr j)
  have hv : ∀ l,0≤v l := fun l => ((physical_hartree_self_consistent hν hg he hs).1 l).1.le
  have t := anchored_rank_decay hν hg he v hv hh
    (hd.trans (le_max_left D (1+6*(1/ν^2)))) _ _ (with_insertions_test hν hg he hs loc F hf)
    (insert y (insert z (originalLabels (I) s))) flow
    (x:=Sum.inl x) (y:=z) (by simp [y,z,originalLabels,hx]) (by simp) (by simp [z])
  simp [z,y,originalLabels,Finset.prod_insert,Finset.card_insert_of_notMem,Finset.prod_map] at t
  unfold insertedTwice
  simp [originalLabels,siteTail]
  apply t.trans_eq
  ring


end
end SlabHeat3D
