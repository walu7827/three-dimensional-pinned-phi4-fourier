import SlabHeat3D.Tail200Mix
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

variable {B D H G L d : ℝ} {q : ℕ} (x : InputBoard ν D H n M) (c : InputClock B L)
local notation "V" => hartreeEnergyRoot n M p zero_le_one x.he x.hs

private def unit200 (y : DensityInput ν B D H L G n) :=
  y.test (fun _ => 1) (memLp_const _) (by simp)

theorem face200_input (h : LinearGap200 (n:=n) (M:=M) p x.he x.hs B q)
    (r : ∀ y : SignedInput ν B D H L ((1/2)/2) n,
      Integrable (signedTail p y q) ∧ ‖∫ η,signedTail p y q η‖<d) :
    Small200 p x.he x.hs B q d (fun η => c.b η • faceHessian V (η/n)) := by
  have t := r (unit200 (faceDensityInput p x c))
  change Integrable (omittedFrequency p zero_le_one x.he x.hs B (fun _ => 1) c.b
    (frequencyInput n M (Ioi 0) (fun t => halfSlots (faceTimeHessian V t))) q) ∧
    ‖∫ η,omittedFrequency p zero_le_one x.he x.hs B (fun _ => 1) c.b
      (frequencyInput n M (Ioi 0) (fun t => halfSlots (faceTimeHessian V t))) q η‖<d at t
  unfold Small200
  simp_rw [gap200_weight p x.he x.hs h]
  unfold omittedFrequency at t
  simp_rw [frequency_half_slots,integrated_face] at t
  exact t

theorem bulk200_input (hn : 0<n) (hb : 0≤B) (A : J → J → ℂ) (gp : 0≤G)
    (op : PairBound A G) (h : LinearGap200 (n:=n) (M:=M) p x.he x.hs B q)
    (r : ∀ y : SignedInput ν B D H L (B*G/2) n,
      Integrable (signedTail p y q) ∧ ‖∫ η,signedTail p y q η‖<d) :
    Small200 p x.he x.hs B q d (fun η => c.b η • bulkHessian V A B (η/n)) := by
  have t := r (unit200 (bulkDensityInput p x c hn hb A gp op))
  let f := frequencyInput n M (Ioc 0 (B*n)) (fun t => halfSlots (bulkTimeHessian V A t))
  change Integrable (omittedFrequency p zero_le_one x.he x.hs B (fun _ => 1) c.b f q) ∧
    ‖∫ η,omittedFrequency p zero_le_one x.he x.hs B (fun _ => 1) c.b f q η‖<d at t
  unfold Small200
  simp_rw [gap200_weight p x.he x.hs h]
  unfold omittedFrequency f at t
  simp_rw [frequency_half_slots] at t
  exact t

end
end SlabHeat3D.EulerSum
