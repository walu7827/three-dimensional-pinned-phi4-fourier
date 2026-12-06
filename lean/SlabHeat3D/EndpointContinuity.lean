import SlabHeat3D.EndpointInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

variable {ν : ℝ} {x : PacketPoint} {k : PacketPoint → ℝ}


/-- Away from grazing and from the wall times of this ray the entire
leg is locally fixed. No uniform separation over the frame is needed. -/
theorem endpoint_signal_cont_at (hν : 0<ν) (ck : ContinuousAt k x) (hk : Real.sin (k x)≠0)
    {f : PacketPoint → ℂ} (c : Continuous f) (s : Bool) (a : ℝ)
    (gap : rayGap (limitingNormalMass ν x.2.2.1 x.2.2.2) x.1 a s (k x) (endpointLeg (limitingNormalMass ν x.2.2.1 x.2.2.2) x.1 s (k x) a) ∈
      Ioo (0:ℝ) 1) :
    ContinuousAt (fun t : PacketPoint => endpointSignal ν f t.1 (k t) t.2.2.1 t.2.2.2 s a) x := by
  let j := endpointLeg (limitingNormalMass ν x.2.2.1 x.2.2.2) x.1 s (k x) a
  let w := firstWall s (k x)
  have p := band_frequency_pos (limit_mass_positive hν x.2.2.1 x.2.2.2) (k x)
  have cs : ContinuousAt (fun t => Real.sin (k t)) x := Real.continuous_sin.continuousAt.comp ck
  have wall : ∀ᶠ t in 𝓝 x,firstWall s (k t)=w := by
    have u := (cs.const_mul (waveSign s)).tendsto
    have nz : waveSign s*Real.sin (k x)≠0 := mul_ne_zero (by cases s <;> simp [waveSign]) hk
    rcases lt_or_gt_of_ne nz with h|h
    · filter_upwards [u.eventually (gt_mem_nhds h)] with t ht
      simp [w,firstWall,not_lt_of_ge ht.le,not_lt_of_ge h.le]
    · filter_upwards [u.eventually (lt_mem_nhds h)] with t ht
      simp [w,firstWall,ht,h]
  have v : ContinuousAt (fun t => normalTravel (limitingNormalMass ν t.2.2.1 t.2.2.2) (k t)) x :=
    cs.abs.div (by unfold bandFrequency limitingNormalMass; fun_prop) p.ne'
  let r := fun t : PacketPoint => firstSpan w t.1+j-normalTravel (limitingNormalMass ν t.2.2.1 t.2.2.2) (k t)*a
  have cr : ContinuousAt r x := by
    unfold r
    apply ContinuousAt.sub
    · unfold firstSpan; split <;> fun_prop
    · exact v.mul continuousAt_const
  have near := cr.eventually_mem (isOpen_Ioo.mem_nhds (show r x ∈ Ioo (0:ℝ) 1 from gap))
  have refl : ContinuousAt (fun t => wallReflectivity (limitingNormalMass ν t.2.2.1 t.2.2.2) (k t)) x := by
    unfold wallReflectivity
    apply ContinuousAt.div
    · unfold bandFrequency limitingNormalMass; fun_prop
    · unfold bandFrequency limitingNormalMass; fun_prop
    · positivity
  let pt := fun t : PacketPoint =>
    (firstSpan (imageWall w j) (r t),(((-1:ℝ)^j*k t:ℝ):WaveCircle),t.2.2)
  have cp : ContinuousAt pt x := by
    have z : ContinuousAt (fun t => firstSpan (imageWall w j) (r t)) x := by
      unfold firstSpan
      split
      · exact continuousAt_const.sub cr
      · exact cr
    unfold pt
    fun_prop
  have cf : Continuous (fun y => branchAmplitude f y s) := by
    cases s <;> simp only [branchAmplitude,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  apply ((Complex.continuous_ofReal.continuousAt.comp (refl.pow j)).mul
    (cf.continuousAt.comp cp)).congr_of_eventuallyEq
  filter_upwards [wall,near] with t hw ht
  have leg : endpointLeg (limitingNormalMass ν t.2.2.1 t.2.2.2) t.1 s (k t) a=j := by
    unfold endpointLeg
    rw [hw]
    apply Nat.floor_eq_on_Ico
    change 0<firstSpan w t.1+(j:ℝ)-normalTravel (limitingNormalMass ν t.2.2.1 t.2.2.2) (k t)*a ∧
      firstSpan w t.1+(j:ℝ)-normalTravel (limitingNormalMass ν t.2.2.1 t.2.2.2) (k t)*a<1 at ht
    constructor <;> linarith
  simp only [endpointSignal,leg,rayEndpoint,rayPosition,rayGap,hw,pt,r]
  rfl

end
end SlabHeat3D
