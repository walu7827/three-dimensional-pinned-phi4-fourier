import SlabHeat3D.StaticCovarianceIdentity
import SlabHeat3D.PinnedVariations

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped NNReal
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
variable (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ W 1) {D : ℝ} (hd : 0≤D)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "E" => max D (1+6*(1/ν^2))
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)

include hν hg he hh hd in
theorem static_rank_decay (c : Conf) (hc : ∀ i,0≤c i) (loc : α → I)
    (F : α → Ph → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
    {a y : α} (ha : a ∈ s) (hy : y ∈ s) (hne : a≠y) :
    |jointCumulant (staticLaw ν g ε c h) F s|≤rankPrefactor ν g D s.card*
      Real.exp (-slabDecayRate ν g*(slabDistance (loc a) (loc y)/s.card)) :=
  slab_rank_decay hν hg he c hc hh hd loc F hf s
    (static_gradient_covariance hν hg he c hc hh) ha hy hne

include hh in
theorem hartree_gradient_covariance : GradientCovarianceBound ν g (ρ h) :=
  static_gradient_covariance hν hg he v
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le) hh

include hh hd labels hx in
theorem static_pinned_variations (p : I) (loc : (β → I) → α → I)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=z j)
    (F : (β → I) → α → Ph → ℝ) (hf : ∀ z i,SiteTest (loc z i) D (F z i))
    {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun B (r : ℕ) => (summedRankBase ν g B*(r:ℝ)^13)^r
    (∑ z,|f z h|)≤cost D s.card ∧
    (∑ z,|derivWithin (f z) (W 1) h|)≤ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (W 1) h|)≤ε^2*cost E (s.card+2) :=
  pinned_variation_bounds hν hg he hs hh hd s x e labels hx p loc fixed free F hf
    (hartree_gradient_covariance hν hg he hs hh) hy hne

end
end SlabHeat3D
