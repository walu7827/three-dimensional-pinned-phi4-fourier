import SlabHeat3D.HarmonicTimeAverage
import SlabHeat3D.SourceTimeBoxes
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
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε
local notation "H" => harmonicTransition W
local notation "B" => hartreePerturbation C

/-- Continuous extension off the nonnegative clocks for the change of
variables. All physical evaluations below have u ≥ 0. -/
def firstSourceClock (A : Matrix (Site n M) (Site n M) ℝ) (c : Field n M)
    (ν ε u : ℝ) (f : Ph → ℂ) :=
  truePair ν 1 ε (harmonicTransition A (max u 0) (hartreePerturbation c f)) 0

def secondSourceClock (A : Matrix (Site n M) (Site n M) ℝ) (c : Field n M)
    (ν ε u v : ℝ) (f : Ph → ℂ) :=
  truePair ν 1 ε (hartreePerturbation c
    (harmonicTransition A (max u 0) (hartreePerturbation c f))) v

local notation "R₁" => firstSourceClock W C ν ε
local notation "Z" => secondSourceClock W C ν ε
include hn

theorem first_clock_reads (u : ℝ) : ReadsPolys k (R₁ u) :=
  ((true_reads hν he hn 0).harmonic hν he hs (le_max_right u 0)).force C

theorem second_clock_reads (u v : ℝ) : ReadsPolys k (Z u v) :=
  (((true_reads hν he hn v).force C).harmonic hν he hs (le_max_right u 0)).force C

theorem first_clock_cont {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    Continuous (fun u => R₁ u f) := by
  rw [←continuousOn_univ]
  exact harmonic_read_continuous hν he hs (u:=fun u => max u 0)
    (continuous_id.max continuous_const).continuousOn (fun _ _ => le_max_right _ _)
    (R:=fun _ g => P g 0) (fun _ _ => true_reads hν he hn 0)
    (fun _ _ => continuousOn_const) (hartree_perturbation_degree C hf)

theorem second_clock_cont {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    Continuous (fun p : ℝ × ℝ => Z p.1 p.2 f) := by
  rw [←continuousOn_univ]
  exact harmonic_read_continuous hν he hs (u:=fun p : ℝ × ℝ => max p.1 0)
    (continuous_fst.max continuous_const).continuousOn (fun _ _ => le_max_right _ _)
    (R:=fun p g => P (B g) p.2) (fun p _ => (true_reads hν he hn p.2).force C)
    (fun _ hg => ((true_read_continuous hν he hn (hartree_perturbation_degree C hg)).comp
      continuous_snd).continuousOn) (hartree_perturbation_degree C hf)

theorem first_full_clock {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    Continuous (fun p : ℝ × ℝ => R₁ p.2 (H (max p.1 0) f)) := by
  rw [←continuousOn_univ]
  exact harmonic_read_continuous hν he hs (u:=fun p : ℝ × ℝ => max p.1 0)
    (continuous_fst.max continuous_const).continuousOn (fun _ _ => le_max_right _ _)
    (R:=fun p => R₁ p.2) (fun p _ => first_clock_reads hν he hs hn p.2)
    (fun _ hg => ((first_clock_cont hν he hs hn hg).comp continuous_snd).continuousOn) hf

theorem second_full_clock {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    Continuous (fun p : ℝ × ℝ × ℝ => Z p.2.1 p.2.2 (H (max p.1 0) f)) := by
  rw [←continuousOn_univ]
  exact harmonic_read_continuous hν he hs (u:=fun p : ℝ × ℝ × ℝ => max p.1 0)
    (continuous_fst.max continuous_const).continuousOn (fun _ _ => le_max_right _ _)
    (R:=fun p => Z p.2.1 p.2.2) (fun p _ => second_clock_reads hν he hs hn _ _)
    (fun _ hg => ((second_clock_cont hν he hs hn hg).comp continuous_snd).continuousOn) hf

end
end SlabHeat3D
