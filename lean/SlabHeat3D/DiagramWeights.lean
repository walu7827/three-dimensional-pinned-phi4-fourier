import SlabHeat3D.DiagramSites
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

open MeasureTheory
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable (μ H : Measure (Phase n M)) (A : Finset α) (c : α → Bool)

/-- Raw position and momentum coordinates, in the chart used in
R11 and R14 after the physical rows have been restored. -/
def siteField (t : Bool) (i : Site n M) (x : Phase n M) :=
  energyChart 1 x (if t then Sum.inr i else Sum.inl i)

def pairCov (b : PairBlock p) (i j : Site n M) : ℂ :=
  let f := fun x => siteField (c (firstPair p b)) i x*siteField (c (lastPair p b)) j x
  (((∫ x,f x ∂μ)-
    (if (b.val.val ∩ A).Nonempty ∧ (b.val.val\A).Nonempty then 0 else ∫ x,f x ∂H):ℝ):ℂ)

theorem pair_weight (z : α → Site n M) (b : PairBlock p) :
    (wickBlock μ H (fun i => siteField (c i) (z i)) A b.val.val:ℂ)=
      pairCov p μ H A c b (z (firstPair p b)) (z (lastPair p b)) := by
  have m (ρ : Measure (Phase n M)) :
      labelMoment ρ (fun i => siteField (c i) (z i)) b.val.val=
      ∫ x,siteField (c (firstPair p b)) (z (firstPair p b)) x*
        siteField (c (lastPair p b)) (z (lastPair p b)) x ∂ρ := by
    simp only [labelMoment,(pair_labels p b).2,prod_pair (pair_labels p b).1]
  rw [wickBlock,if_pos b.property,m,m]
  rfl

variable [IsProbabilityMeasure μ]

theorem higher_weight (z : α → Site n M) (b : OtherBlock p) :
    wickBlock μ H (fun i => siteField (c i) (z i)) A b.val.val=
      jointCumulant μ (coordinate (fun i => c (labelLeg p b i))
        ((groupSites p S z).2.1 b) ((groupSites p S z).2.2 b)) univ := by
  rw [wickBlock,if_neg b.property]
  refine (congrArg (jointCumulant μ (fun i => siteField (c i) (z i)))
    (label_image p b).symm).trans ?_
  rw [joint_cumulant_map (labelLeg p b) μ _ univ_nonempty]
  apply joint_cumulant_congr
  intro i _
  funext x
  simp only [Function.comp_apply,coordinate,siteField,occurrence,group_other]

variable {V : Type*} [Fintype V] (w : V → Site n M → ℂ)

/-- Exactly one cumulant at each higher vertex and only the original
diagonal weight at old vertices. -/
theorem diagram_vertices (ev : ∀ b ∈ p.parts,Even b.card) (f : V → Site n M)
    (z : α → Site n M) :
    let u := Sum.elim f (groupSites p S z).2.1
    let v := extraAssignment (V:=V) p S (groupSites p S z).2.2
    (∏ i,physicalVertex μ (diagramComponent p c i) (diagramWeight p w i) (u i) (v i))=
      (∏ i,w i (f i))*∏ b : OtherBlock p,
        (wickBlock μ H (fun j => siteField (c j) (z j)) A b.val.val:ℂ) := by
  intro u v
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply prod_congr rfl
    intro i _
    have e : Fintype.card (extraSite p (Sum.inl i))=0 := by
      change Fintype.card ↥(∅ : Finset α)=0
      simp
    rw [physicalVertex,if_pos e]
    rfl
  · apply prod_congr rfl
    intro b _
    have e : Fintype.card (extraSite p (Sum.inr b : DiagramVertex p V))≠0 :=
      rest_nonempty p ev b
    rw [physicalVertex,if_neg e,higher_weight]
    exact one_mul _

end
end SlabHeat3D.EulerSum
