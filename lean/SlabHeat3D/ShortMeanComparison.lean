import SlabHeat3D.SlabMeanPair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε
local notation "V₀" => (slabVolume n M:ℂ)

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (X : ∀ i,(a i).Input n M)
local notation "F" => diagramSum a X U

variable {R C : ℝ} (hR : 0<R)
local notation "M₀" => harmonicMean U R F

include hR in
theorem mean_pair_right {f : Ph → ℂ} (hf : TG f)
    (b : ∀ t ∈ Set.Icc 0 R,
      ‖slabPair G f (harmonicTransition U t F)-slabPair H f (harmonicTransition U t F)‖≤C) :
    ‖slabPair G f M₀-slabPair H f M₀‖≤C := by
  have h := (diagram_mean_read hν he hs a X hR.le).2
  obtain ⟨g,p⟩ := h _ (slabPair_reads hν he hs G (.inl rfl) hf)
  obtain ⟨j,q⟩ := h _ (slabPair_reads hν he hs H (.inr rfl) hf)
  rw [p,q]
  exact timeMean_difference hR g j b

include hR in
/-- Average first with the other time fixed, then reverse the slots
and average again. Each time integral is divided by R. -/
theorem mean_power_difference (odd : ∀ x,F (slabReflection x)= -F x)
    (b : ∀ t u,0≤t → 0≤u →
      let f := harmonicTransition U t F
      let g := harmonicTransition U u F
      ‖(centeredPair G f g-centeredPair H f g)/V₀‖≤C) :
    |testPower ν 1 ε M₀-slabPower H M₀|≤C := by
  have m := phase_polys_growth (diagram_mean_read hν he hs a X hR.le).1
  change |slabPower G M₀-slabPower H M₀|≤C
  rw [←slabPair_self,←slabPair_self]
  refine (abs_norm_sub_norm_le _ _).trans (mean_pair_right hν he hs a X hR m ?_)
  intro t ht
  have g := sum_transition_growth hν he hs a X ht.1
  have j := sum_transition_odd hν he hs a X ht.1 odd
  rw [slabPair_swap G M₀,slabPair_swap H M₀,←map_sub,RCLike.norm_conj]
  apply mean_pair_right hν he hs a X hR g
  intro u hu
  have e := b t u ht.1 hu.1
  dsimp only at e
  rw [sub_div,odd_slabPair hν he hs G (.inl rfl) g j,
    odd_slabPair hν he hs H (.inr rfl) g j] at e
  exact e

end
end SlabHeat3D.EulerSum
