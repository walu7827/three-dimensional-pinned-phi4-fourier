import SlabHeat3D.StaticRankCluster
import SlabHeat3D.SlabWeightedGreen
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
variable {α : Type*} [DecidableEq α] {D : ℝ} (hd : 0≤D)
variable (loc : α → Site n M) (F : α → Phase n M → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
variable (s : Finset α) {r : ℕ} (hr : s.card≤r)
variable (flow : GradientCovarianceBound ν g (staticLaw ν g ε c h))

def rankPrefactor (ν g D : ℝ) (r : ℕ) :=
  (rankBase ν D (slabGreenBound ν g)*(r:ℝ)^7)^r

def rankRate (ν g : ℝ) (r : ℕ) := slabDecayRate ν g/(r:ℝ)^2

include hν hg in
theorem rank_rate_pos (hr : 0<r) : 0<rankRate ν g r :=
  div_pos (slab_decay_pos hν hg) (by positivity)

include hν hg hd in
theorem rank_prefactor_nonneg (k : ℕ) : 0≤rankPrefactor ν g D k := by
  have a := slab_green_bound_pos hν hg
  unfold rankPrefactor rankBase
  positivity

include hν hg he hc hh hd hf flow
/-- R21 §2 with the actual weighted row bound. Only the R7 gradient
covariance estimate is still an analytic input. -/
theorem slab_rank_decay {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) :
    |jointCumulant (μ h) F s|≤rankPrefactor ν g D s.card*
      Real.exp (-slabDecayRate ν g*(slabDistance (loc x) (loc y)/s.card)) :=
  static_rank_cluster hν hg he c hc hh hd loc F hf s flow slabDistance slab_distance_self
    (slab_decay_pos hν hg).le (slab_green_bound_pos hν hg).le
    (slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=0) (fun _ => le_rfl))
    slab_distance_triangle hx hy hne (slab_distance_nonneg _ _)

/-- Distribute the diameter exponential over all labels relative to one
fixed occurrence. Repeated positions cause no division by distance. -/
theorem anchored_rank_decay {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) :
    |jointCumulant (μ h) F s|≤rankPrefactor ν g D s.card*
      ∏ j ∈ s,Real.exp (-rankRate ν g s.card*slabDistance (loc x) (loc j)) := by
  let d := fun j => slabDistance (loc x) (loc j)
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image (s.erase x) d
    ⟨y,Finset.mem_erase.mpr ⟨hne.symm,hy⟩⟩
  have a (j) (hj : j ∈ s) : d j≤d z := by
    by_cases e : j=x
    · subst j
      simpa only [d,slab_distance_self] using slab_distance_nonneg (loc x) (loc z)
    · exact hm j (Finset.mem_erase.mpr ⟨e,hj⟩)
  obtain ⟨ne,hz'⟩ := Finset.mem_erase.mp hz
  apply (slab_rank_decay hν hg he c hc hh hd loc F hf s flow hx hz' ne.symm).trans
  apply mul_le_mul_of_nonneg_left _ (rank_prefactor_nonneg hν hg hd _)
  rw [←Real.exp_sum,Real.exp_le_exp,←Finset.mul_sum]
  have t : (∑ j ∈ s,d j)≤s.card*d z := by simpa using Finset.sum_le_sum a
  have p : 0<(s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
  have b := mul_le_mul_of_nonpos_left t (neg_nonpos.mpr
    (rank_rate_pos hν hg (Finset.card_pos.mpr ⟨x,hx⟩)).le)
  apply le_trans _ b
  change -slabDecayRate ν g*(d z/s.card)≤ -rankRate ν g s.card*(s.card*d z)
  unfold rankRate
  exact le_of_eq (by field_simp)


end
end SlabHeat3D
