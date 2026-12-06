import SlabHeat3D.GradeCurve
import SlabHeat3D.SlabRead
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
variable (hn : 0<n)
local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε
variable {B : ℝ} {k : ℕ}
local notation "Wave" => GradeCurve (n:=n) (M:=M) hν hg he B
local notation "Lo" => layerDown hν hg he
local notation "Mid" => layerSame hν hg he
local notation "Hi" => layerUp hν hg he
local notation "Dt" => layerSlope hν hg he

theorem layer_down_cont (z : Wave k) : ContinuousOn (Lo z) (Icc 0 B) :=
  layer_block_cont hν hg he z _
theorem layer_same_cont (z : Wave k) : ContinuousOn (Mid z) (Icc 0 B) :=
  layer_block_cont hν hg he z _
theorem layer_up_cont (z : Wave k) : ContinuousOn (Hi z) (Icc 0 B) :=
  layer_block_cont hν hg he z _

include hn in
theorem layer_balance (hb : 0≤B) (z : Wave k) :
    Λ B (Dt z)=N • (Λ B (Lo z)+Λ B (Mid z)+Λ B (Hi z)) := by
  have h := finite_trial_data hν hg he univ (fun i => (z.degree i).temperate)
    (c:=z.c) (d:=z.d) (fun i _ => z.cont i) (fun i _ => z.slope i)
    (fun i _ => z.deriv i)
  have e : Λ B (Dt z)=N • Λ B (layerOutput hν hg he z) :=
    slab_read_parts hν hg he hn hb h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (layer_initial hν hg he z) (layer_terminal hν hg he hn z B)
  have a := layer_down_cont hν hg he z
  have b := layer_same_cont hν hg he z
  have c := layer_up_cont hν hg he z
  rw [e,layer_split hν hg he hn,slab_read_add hν hg he hn hb (a.add b) c,
    slab_read_add hν hg he hn hb a b]

include hν hg he hn in
theorem layer_error_read (hb : 0≤B) {f : ℝ → H} (a : ContinuousOn f (Icc 0 B))
    (z : Wave k) :
    Λ B (f-N • Mid z)=Λ B f-N • Λ B (Mid z) := by
  have b : ContinuousOn (N • Mid z) (Icc 0 B) := (layer_same_cont hν hg he z).const_smul N
  rw [slab_read_sub hν hg he hn hb a b,slab_read_smul hν hg he hn]

include hn in
theorem layer_return_read (hb : 0≤B) {f : ℝ → H} (a : ContinuousOn f (Icc 0 B))
    (z : Wave k) (w : Wave (k+1)) :
    Λ B (f-N • Mid z-N • Lo w)=Λ B f-N • Λ B (Mid z)-N • Λ B (Lo w) := by
  have b : ContinuousOn (N • Mid z) (Icc 0 B) := (layer_same_cont hν hg he z).const_smul N
  have c : ContinuousOn (N • Lo w) (Icc 0 B) := (layer_down_cont hν hg he w).const_smul N
  have t : ContinuousOn (f-N • Mid z) (Icc 0 B) := a.sub b
  rw [slab_read_sub hν hg he hn hb t c,layer_error_read hν hg he hn hb a,
    slab_read_smul hν hg he hn]

end
end SlabHeat3D
