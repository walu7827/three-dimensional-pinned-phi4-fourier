import SlabHeat3D.FreshTimeCost
import SlabHeat3D.MatchOldLayout
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- At the first layer there is just one old leg, so every pair
receives the weighted L¹ estimate, even for arbitrary complex L² weights. -/
theorem first_triple_pair {D C h : ℝ} (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (T : I → ComplexSlots J 1) :
    pairAtTime U h (layerIntegral U R w (newTriple U T))≤
      freshCost ν g C*markIntegral R w*(Real.sqrt (∑ i,cMass (T i))/Real.sqrt V) := by
  have a := fresh_cost_pos (ν:=ν) hg hc
  have b := mark_integral_nonneg R w
  apply pair_at_time_le _ _ _ (by positivity)
  intro s p q
  apply fresh_time_cost hν hg he hs hp hr hc decay hw T (pairLayout s) _ ![p,q]
  by_contra old
  obtain ⟨f,_⟩ := match_old_layout (k:=1) (pairLayout s) old
  have h := Fintype.card_congr f
  simp at h

/-- Both cases of (177) for one unsymmetrized rise, including the
maximum over all pairs. The old contribution retains its own H. -/
theorem raw_rise_pair {D C H h : ℝ} (hR : 0<R) (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1)
    (K : ComplexSlots J (k+1)) (prev : ∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤H) :
    pairAtTime U h (layerIntegral U R w (rawRise U⁻¹ K))≤
      max (freshCost ν g C*markIntegral R w*(cLength K/Real.sqrt V))
        (Real.sqrt (12*(C*(1/ν^2)^2))*Real.sqrt R*H) := by
  have a := fresh_cost_pos (ν:=ν) hg hc
  have b := mark_integral_nonneg R w
  have n := coeff_nonneg K
  apply pair_at_time_le _ _ _ (le_max_of_le_left (by positivity))
  intro s p q
  let e : MarkLayout (k+3) (k+1) := pairLayout s
  change cLength (timedRead U h e ![p,q] _)/Real.sqrt V≤_
  by_cases hit : touchesNew e
  · exact le_max_of_le_left (fresh_rise_time hν hg he hs hp hr hc decay hw K e hit _)
  · obtain ⟨f,eq⟩ := match_old_layout e hit
    rw [same_marks_length _ _ _ _ _ eq]
    exact le_max_of_le_right (inherited_sqrt_time hν hg he hs hR hc.le
      (fun t ht => decay t ⟨ht.1,by linarith [ht.2]⟩) hw unit hp hr f _ K prev)

end
end SlabHeat3D
