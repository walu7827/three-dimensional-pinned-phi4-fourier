import SlabHeat3D.SourceReturnClocks
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "oneSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "C" => hartreeProfile n M hν oneSpring he hs
local notation "H" => harmonicTransition W
local notation "V" => (slabVolume n M:ℂ)
local notation "μ" => (fun T : ℝ => volume.restrict (Ioc 0 T))
local notation "R₁" => firstSourceClock W C ν ε
local notation "R₂" => secondSourceClock W C ν ε

include hn

/-- The two rectangular integrals on the actual slab. S can extend
past T because the cutoff applies to the sum of all elapsed times. -/
theorem physical_time_boxes {T : ℝ} (ht : 0≤T) {S : Set ℝ} (m : MeasurableSet S)
    (sub : Ioc 0 T ⊆ S) (pos : S ⊆ Ioi 0) {w : ℝ → ℂ} (cw : Continuous w)
    (stop : ∀ t,T≤t → w t=0) {Q : Ph → ℂ} (hq : Q ∈ phasePolys n M k) :
    (∫ t in Ioi 0,w t*(preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=
      ((ε:ℂ)*(∫ s in S,∫ u,w (s+u)*R₁ u (H s Q) ∂μ T)+
       (ε:ℂ)^2*(∫ s in S,∫ p,w (s+(p.1+p.2))*R₂ p.1 p.2 (H s Q)
         ∂(μ T).prod (μ T)))/V := by
  let f := fun s u => R₁ u (H (max s 0) Q)
  let g := fun s u v => R₂ u v (H (max s 0) Q)
  have e (t : ℝ) (h : 0≤t) :
      preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t=
      ((ε:ℂ)*(∫ s in 0..t,f s (t-s))+
       (ε:ℂ)^2*(∫ s in 0..t,∫ u in 0..t-s,g s u (t-s-u)))/V := by
    rw [prepared_source_reversal hν he hn (phase_polys_growth hq) h,
      harmonic_source_zero_time hν he hs,←sub_div,double_source_clock hν he hs hn hq h]
    congr 3
    · apply intervalIntegral.integral_congr
      intro s a
      rw [uIcc_of_le h] at a
      simp only [f,firstSourceClock,max_eq_left a.1,max_eq_left (sub_nonneg.mpr a.2)]
    · apply intervalIntegral.integral_congr
      intro s a
      rw [uIcc_of_le h] at a
      apply intervalIntegral.integral_congr
      intro u b
      rw [uIcc_of_le (sub_nonneg.mpr a.2)] at b
      simp only [g,secondSourceClock,max_eq_left a.1,max_eq_left b.1]
  rw [source_time_boxes ht m sub pos cw stop (f:=f) (g:=g)
    (first_full_clock hν he hs hn hq) (second_full_clock hν he hs hn hq) e]
  congr 3
  · apply setIntegral_congr_fun m
    intro s a
    simp only [f,max_eq_left (le_of_lt (show 0<s from pos a))]
  · apply setIntegral_congr_fun m
    intro s a
    simp only [g,max_eq_left (le_of_lt (show 0<s from pos a))]

end
end SlabHeat3D
