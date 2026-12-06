import SlabHeat3D.TrueWickAction
import SlabHeat3D.WickReadClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "D" => energyDriftMatrix W
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε
local notation "B" => hartreePerturbation C

local notation "H" => harmonicTransition W
local notation "T" => (fun {d : ℕ} (a : Fin d → J) (x : Ph) => (energyAppell W ρ a x:ℂ))
variable (hn : 0<n)

include hn

/-- Differentiate the moving true time and the moving harmonic time
together. The two harmonic slot sums transpose and cancel exactly. -/
theorem wick_clock_derivative (K : ComplexSlots J k) {s t : ℝ} (hp : 0<s) (ht : s<t) :
    HasDerivAt (fun u => P (H u (energyAppellTensor W ρ K)) (t-u))
      (-(ε:ℂ)*P (B (H s (energyAppellTensor W ρ K))) (t-s)) s := by
  let b := propagateSlots W s K
  let F := fun a : Fin k → J => P (T a) (t-s)
  let A := fun a : Fin k → J => P (B (T a)) (t-s)
  let U := fun a => ∑ h,∑ i,(D (a h) i:ℂ)*F (Function.update a h i)
  let V := fun a => ∑ h,∑ i,(D i (a h):ℂ)*b (Function.update a h i)
  have d (a : Fin k → J) : HasDerivAt (fun u => propagateSlots W u K a*P (T a) (t-u))
      (V a*F a+b a*((U a+(ε:ℂ)*A a)*(-1))) s := by
    have u : HasDerivAt (fun v => t-v) (-1) s := by simpa using (hasDerivAt_id' s).const_sub t
    have r := (true_wick_deriv hν he hs hn a (sub_pos.mpr ht)).scomp s u
    rw [neg_smul,one_smul] at r
    rw [mul_neg_one]
    exact (propagate_label_deriv W K a s).mul r
  have e := HasDerivAt.fun_sum (u:=univ) (fun a _ => d a)
  refine (e.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have q := wick_read_clock hν he hs (le_refl k)
      ((true_reads hν he hn (t-s)).force C) K hp.le
    change P (B (H s (energyAppellTensor W ρ K))) (t-s)=∑ a,b a*A a at q
    rw [q]
    have r : (∑ a,U a*b a)=∑ a,F a*V a := wick_transpose W b F
    calc
      _ = (∑ a,F a*V a)-(∑ a,U a*b a)-(ε:ℂ)*∑ a,b a*A a := by
        rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [r]; ring
  · filter_upwards [Ioi_mem_nhds hp] with u hu
    exact wick_read_clock hν he hs (le_refl k) (true_reads hν he hn (t-u)) K (le_of_lt hu)

end
end SlabHeat3D
