import SlabHeat3D.Macro190Mix
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

variable {D H B L C e : ℝ} (x : InputBoard ν D H n M) (c : InputClock B L)
local notation "V" => hartreeEnergyRoot n M p zero_le_one x.he x.hs

theorem face190_input (hn : 0<n) (hb : 0≤B)
    (h : TimeDensityBounds B n C e (labelledDensity p x c (faceHessian V))) :
    Bounds190 p x.he x.hs B C e (fun η => c.b η • faceHessian V (η/n)) := by
  apply weighted190 p x.he x.hs hn hb
  · intro v
    have q := late_frequency_input (M:=M) hn c.ib c.kernel measurableSet_Ioi
      (fun _ t => le_of_lt t) (v:=fun t => halfSlots (faceTimeHessian V t))
      (half_input_integrable (face_time_integrable p zero_le_one x.he x.hs)) v
    simp_rw [frequency_half_slots,integrated_face] at q
    exact q
  rw [labelled_density_eq p x c (faceHessian V) (face_hessian_symmetric V) (fun _ => rfl)]
  exact h

theorem packet190_input (hn : 0<n) (hb : 0≤B)
    (u : Fin (n+1) → ℂ) (f : PacketPoint → ℂ)
    (h : TimeDensityBounds B n C e
      (labelledDensity p x c (bulkHessian V (packetHessian u f) B))) :
    Bounds190 p x.he x.hs B C e
      (fun η => c.b η • bulkHessian V (packetHessian u f) B (η/n)) := by
  apply weighted190 p x.he x.hs hn hb
  · intro v
    have q := late_frequency_input (M:=M) hn c.ib c.kernel measurableSet_Ioc
      (fun _ t => t.1.le) (v:=fun t => halfSlots (bulkTimeHessian V (packetHessian u f) t))
      (half_input_integrable (bulk_time_integrable _ _ B)) v
    simp_rw [frequency_half_slots] at q
    exact q
  rw [labelled_density_eq p x c (bulkHessian V (packetHessian u f) B)
    (bulk_hessian_symmetric (packet_odd_symmetric _) V B) (fun _ => rfl)]
  exact h

end
end SlabHeat3D.EulerSum
