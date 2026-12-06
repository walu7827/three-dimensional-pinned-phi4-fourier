import SlabHeat3D.InsertedDecay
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
variable (flow : GradientCovarianceBound ν g
  (staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))
local notation "E" => max D (1+6*(1/ν^2))

include hν hg he hh hd hf hx flow
theorem sum_inserted_once :
    let r := s.card+1
    (∑ i,|insertedOnce v (ρ h) F s i|)≤
      (rankPrefactor ν g E r*tailCost ν g r)*
        ∏ j ∈ s,siteTail ν g r (loc x) (loc j) := by
  let r := s.card+1
  let A := rankPrefactor ν g E r
  let U := ∏ j ∈ s,siteTail ν g r (loc x) (loc j)
  have ha : 0≤A := rank_prefactor_nonneg hν hg (hd.trans (le_max_left _ _)) _
  have hu : 0≤U := Finset.prod_nonneg fun _ _ => site_tail_nonneg _ _ _ _ _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    inserted_once_decay hν hg he hs hh hd loc F hf s hx flow i)).trans
  change (∑ i,A*U*siteTail ν g r (loc x) i)≤A*tailCost ν g r*U
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (site_tail_sum hν hg (Nat.succ_pos _) (loc x))
    (mul_nonneg ha hu)).trans_eq (by ring)

theorem sum_inserted_twice :
    let r := s.card+2
    (∑ i,∑ j,|insertedTwice v (ρ h) F s i j|)≤
      (rankPrefactor ν g E r*tailCost ν g r^2)*
        ∏ l ∈ s,siteTail ν g r (loc x) (loc l) := by
  let r := s.card+2
  let A := rankPrefactor ν g E r
  let U := ∏ j ∈ s,siteTail ν g r (loc x) (loc j)
  have ha : 0≤A := rank_prefactor_nonneg hν hg (hd.trans (le_max_left _ _)) _
  have hu : 0≤U := Finset.prod_nonneg fun _ _ => site_tail_nonneg _ _ _ _ _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      inserted_twice_decay hν hg he hs hh hd loc F hf s hx flow i j))).trans
  let f := siteTail ν g r (loc x)
  change (∑ i,∑ j,A*U*f i*f j)≤A*tailCost ν g r^2*U
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have b : (∑ i,f i)^2≤tailCost ν g r^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => site_tail_nonneg _ _ _ _ _)
      (site_tail_sum hν hg (by unfold r; omega) (loc x)) 2
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg ha hu)]


end
end SlabHeat3D
