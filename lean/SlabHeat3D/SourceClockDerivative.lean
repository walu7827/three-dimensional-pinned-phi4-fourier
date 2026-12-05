import SlabHeat3D.WickClockDerivative
import SlabHeat3D.HarmonicReadContinuity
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

theorem source_clock_derivative {f : Ph → ℂ} (hf : f ∈ phasePolys n M k)
    {s t : ℝ} (hp : 0<s) (ht : s<t) :
    HasDerivAt (fun u => P (H u f) (t-u)) (-(ε:ℂ)*P (B (H s f)) (t-s)) s := by
  have a (u : ℝ) (hu : 0≤u) : ReadsPolys k (fun g => P (H u g) (t-u)) :=
    (true_reads hν he hn (t-u)).harmonic hν he hs hu
  have b : ReadsPolys k (fun g => P (B (H s g)) (t-s)) :=
    ((true_reads hν he hn (t-s)).force C).harmonic hν he hs hp.le
  refine wick_poly_induction hν he hs
    (p:=fun g => HasDerivAt (fun u => P (H u g) (t-u)) (-(ε:ℂ)*P (B (H s g)) (t-s)) s)
    ?_ ?_ (fun _ _ K => wick_clock_derivative hν he hs hn K hp ht) hf
  · intro f g hf hg df dg
    rw [b.add hf hg,mul_add]
    refine (df.add dg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with u hu
    exact (a u (le_of_lt hu)).add hf hg
  · intro z f hf df
    rw [b.scale hf,mul_left_comm]
    refine (df.const_mul z).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with u hu
    exact (a u (le_of_lt hu)).scale hf z

theorem source_force_continuous {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) (t : ℝ) :
    ContinuousOn (fun s => P (B (H s f)) (t-s)) (Icc 0 t) := by
  refine harmonic_read_continuous hν he hs (u:=id) continuousOn_id (fun _ h => h.1)
    (R:=fun s g => P (B g) (t-s)) (fun s _ => (true_reads hν he hn (t-s)).force C) ?_ hf
  intro g hg
  exact (true_read_continuous hν he hn (hartree_perturbation_degree C hg)).comp_continuousOn
    (continuousOn_const.sub continuousOn_id)

/-- First Duhamel step of R13 (112), also applicable to the entire
polynomial left by the first B. The true evolution is on the source. -/
theorem source_duhamel {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) {t : ℝ} (ht : 0≤t) :
    P f t-P (H t f) 0=(ε:ℂ)*∫ s in 0..t,P (B (H s f)) (t-s) := by
  have c : ContinuousOn (fun s => P (H s f) (t-s)) (Icc 0 t) :=
    harmonic_read_continuous hν he hs (u:=id) continuousOn_id (fun _ h => h.1)
      (R:=fun s g => P g (t-s)) (fun s _ => true_reads hν he hn (t-s))
      (fun g hg => (true_read_continuous hν he hn hg).comp_continuousOn
        (continuousOn_const.sub continuousOn_id)) hf
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht c
    (fun s h => source_clock_derivative hν he hs hn hf h.1 h.2)
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        exact ((continuousOn_const.mul (source_force_continuous hν he hs hn hf t)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_const_mul,sub_self,sub_zero,harmonic_initial_poly hν he hs hf] at r
  linear_combination r

end
end SlabHeat3D
