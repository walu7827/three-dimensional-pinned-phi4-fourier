import SlabHeat3D.Crossing231Symbols
import SlabHeat3D.Crossing233Physical
import SlabHeat3D.FrameEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology EulerSum
open scoped ComplexConjugate SchwartzMap FourierTransform
variable {ν ℓ r : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hr : 0<r)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1)
local notation "U" => fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n)
local notation "z" => fun n q s => frameLabel n (m n) q s

include hm scale hl hr in
theorem physical232 :
    Tendsto (fun n => harmonicFlux233 (U n) (r/ε n^2)) atTop
      (𝓝 (bathAverage ν (freeExit ν ℓ) r)) := by
  obtain ⟨f,hf,hf1⟩ := frame_envelope_exists
  have b (s : Bool) := symbols231 hν he hs scale hm f hf hf1 s
  have k : 0≤storeCost231 ν := by
    have : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one zero_le_one)
    unfold storeCost231
    positivity
  have d : 0≤4*(1+1/ν) := by positivity
  have a := volume_bath232 (E:=fun n => storageMat229 (U n)) (I:=fun n => currentMat229 (U n))
    hν he hs scale hm hl hr f hf hf1 k
    ((eventually_gt_atTop 0).mono fun n h => storage_uniform231 hν (he n) (hs n) h)
    d (Eventually.of_forall fun n => current_uniform231 hν (he n) (hs n))
    (fun s => (b s).mono fun _ e => e.1) (fun s => (b s).mono fun _ e => e.2)
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0,positive152 he scale hl] with n hn ha
  exact (harmonic_trace229 hν (he n) (hs n) hn (show 0<r/ε n^2 by positivity)).symm

end
end SlabHeat3D
