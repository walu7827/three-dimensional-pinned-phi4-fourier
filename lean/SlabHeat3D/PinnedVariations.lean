import SlabHeat3D.PinnedCumulantSums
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

variable {β : Type*} [DecidableEq β] [Fintype β]
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)
    (p : Site n M) (loc : (β → Site n M) → α → Site n M)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=z j)
    (F : (β → Site n M) → α → Phase n M → ℝ)
    (hf : ∀ z i,SiteTest (loc z i) D (F z i))
variable (flow : GradientCovarianceBound ν g
  (staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))
local notation "E" => max D (1+6*(1/ν^2))

include hh hx hf in
omit [DecidableEq β] [Fintype β] in
theorem inserted_derivative_values (z : β → I) :
    let f := fun t => jointCumulant (ρ t) (F z) s
    derivWithin f J₀ h= -ε*∑ i,insertedOnce v (ρ h) (F z) s i ∧
    iteratedDerivWithin 2 f J₀ h=ε^2*∑ i,∑ j,insertedTwice v (ρ h) (F z) s i j := by
  intro f
  let b := fun t => -ε*∑ i,insertedOnce v (ρ t) (F z) s i
  have t := inserted_derivatives hν hg he hs (loc z) (F z) (hf z) s hx
  have u := uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num)
  have a : Set.EqOn (derivWithin f J₀) b J₀ :=
    fun l hl => (t l hl).1.derivWithin (u l hl)
  refine ⟨a hh,?_⟩
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,derivWithin_congr a (a hh)]
  exact (t h hh).2.derivWithin (u h hh)

include hh hd labels hx fixed free hf flow
/-- R21 §2, step 2. The only unproved physical input is the R7
gradient covariance inequality at the evaluation point. Both endpoint
derivatives are taken within the interpolation interval. -/
theorem pinned_variation_bounds {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun L (r : ℕ) => (summedRankBase ν g L*(r:ℝ)^13)^(r:ℕ)
    (∑ z,|f z h|)≤cost D s.card ∧
    (∑ z,|derivWithin (f z) J₀ h|)≤ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) J₀ h|)≤ε^2*cost E (s.card+2) := by
  intro f cost
  have hE : 0≤E := hd.trans (le_max_left _ _)
  have b := inserted_derivative_values hν hg he hs hh s x hx loc F hf
  have a₀ := pinned_cumulant_sum hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow hy hne
  have a₁ := pinned_first_sum hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow
  have a₂ := pinned_second_sum hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow
  refine ⟨a₀.trans (summed_rank_growth hν hg hd (Finset.card_pos.mpr ⟨x,hx⟩)),?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (a₁.trans (summed_rank_growth hν hg hE (by omega))) he)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    change |derivWithin (fun t => jointCumulant (ρ t) (F z) s) J₀ h|≤_
    rw [(b z).1,abs_mul,abs_neg,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (a₂.trans (summed_rank_growth hν hg hE (by omega))) (sq_nonneg ε))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    change |iteratedDerivWithin 2 (fun t => jointCumulant (ρ t) (F z) s) J₀ h|≤_
    rw [(b z).2,abs_mul,abs_of_nonneg (sq_nonneg ε)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)


end
end SlabHeat3D
