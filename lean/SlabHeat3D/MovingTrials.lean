import SlabHeat3D.TrialVectors
import SlabHeat3D.GeneratorCost
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ι : Type*}
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
local notation "L" => generator ν g ε 0
local notation "T" => trialVector hν hg he
local notation "J" => generatedVector hν hg he

theorem finite_trial_data (s : Finset ι) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) {B : ℝ} {c d : ι → ℝ → ℂ}
    (u : ∀ i ∈ s, ContinuousOn (c i) (Icc 0 B))
    (v : ∀ i ∈ s, ContinuousOn (d i) (Icc 0 B))
    (e : ∀ i ∈ s, ∀ r ∈ Ioo 0 B, HasDerivAt (c i) (d i r) r) :
    let Z := fun r => ∑ i ∈ s, c i r • T (h i)
    let D := fun r => ∑ i ∈ s, d i r • T (h i)
    let W := fun r => ∑ i ∈ s, c i r • J (h i)
    ContinuousOn Z (Icc 0 B) ∧ ContinuousOn D (Icc 0 B) ∧ ContinuousOn W (Icc 0 B) ∧
      (∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r) ∧
      (∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) := by
  exact ⟨continuousOn_finset_sum s (fun i hi => (u i hi).smul continuousOn_const),
    continuousOn_finset_sum s (fun i hi => (v i hi).smul continuousOn_const),
    continuousOn_finset_sum s (fun i hi => (u i hi).smul continuousOn_const),
    fun r hr => HasDerivAt.fun_sum (u:=s) (fun i hi => (e i hi r hr).smul_const (T (h i))),
    fun r _ => trial_on_generator hν hg he s (fun i => c i r) h⟩

theorem finite_trial_bound (hn : 0<n) (s : Finset ι) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) {B : ℝ} {c d : ι → ℝ → ℂ}
    (u : ∀ i ∈ s, ContinuousOn (c i) (Icc 0 B))
    (v : ∀ i ∈ s, ContinuousOn (d i) (Icc 0 B))
    (e : ∀ i ∈ s, ∀ r ∈ Ioo 0 B, HasDerivAt (c i) (d i r) r) (hb : 0<B) :
    let Z := fun r => ∑ i ∈ s, c i r • T (h i)
    let D := fun r => ∑ i ∈ s, d i r • T (h i)
    let W := fun r => ∑ i ∈ s, c i r • J (h i)
    ‖∫ r in (0:ℝ)..B, clockPair ν g ε B (W r) r‖^2 ≤
      3*(B*timeEnergy n M B D+
        2*((2*timeEnergy n M B Z+2*B^2*timeEnergy n M B D)/B))/((n:ℝ)+1) := by
  have q := finite_trial_data hν hg he s h u v e
  exact generator_h1_bound hν hg he hn hb q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2


end
end SlabHeat3D
