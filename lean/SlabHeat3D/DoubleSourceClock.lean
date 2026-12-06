import SlabHeat3D.SourceClockDerivative
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε
local notation "B" => hartreePerturbation C

local notation "H" => harmonicTransition W
variable (hn : 0<n)

include hn

theorem first_return_continuous {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) (t : ℝ) :
    ContinuousOn (fun s => P (H (t-s) (B (H s f))) 0) (Icc 0 t) := by
  refine harmonic_read_continuous hν he hs (u:=id) continuousOn_id (fun _ h => h.1)
    (R:=fun s g => P (H (t-s) (B g)) 0)
    (fun s h => ((true_reads hν he hn 0).harmonic hν he hs (sub_nonneg.mpr h.2)).force C) ?_ hf
  intro g hg
  exact harmonic_read_continuous hν he hs (u:=fun s => t-s)
    (continuousOn_const.sub continuousOn_id) (fun _ h => sub_nonneg.mpr h.2)
    (R:=fun _ p => P p 0) (fun _ _ => true_reads hν he hn 0)
    (fun _ _ => continuousOn_const) (hartree_perturbation_degree C hg)

/-- R13 (112) before Fourier inversion. The remaining true time is
t-s-u. Integrate the difference first to keep the identity valid at ε=0. -/
theorem double_source_clock {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) {t : ℝ} (ht : 0≤t) :
    P f t-P (H t f) 0=
      (ε:ℂ)*(∫ s in 0..t,P (H (t-s) (B (H s f))) 0)+
      (ε:ℂ)^2*∫ s in 0..t,∫ u in 0..t-s,P (B (H u (B (H s f)))) (t-s-u) := by
  have a := source_force_continuous hν he hs hn hf t
  have b := first_return_continuous hν he hs hn hf t
  rw [←uIcc_of_le ht] at a b
  have q : (∫ s in 0..t,P (B (H s f)) (t-s))-(∫ s in 0..t,P (H (t-s) (B (H s f))) 0)=
      (ε:ℂ)*∫ s in 0..t,∫ u in 0..t-s,P (B (H u (B (H s f)))) (t-s-u) := by
    rw [←intervalIntegral.integral_sub a.intervalIntegrable b.intervalIntegrable,
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s h
    rw [uIcc_of_le ht] at h
    exact source_duhamel hν he hs hn
      (hartree_perturbation_degree C (harmonic_transition_lower hν unitSpring he hs h.1 hf).2)
      (sub_nonneg.mpr h.2)
  rw [source_duhamel hν he hs hn hf ht]
  linear_combination (ε:ℂ)*q

end
end SlabHeat3D
