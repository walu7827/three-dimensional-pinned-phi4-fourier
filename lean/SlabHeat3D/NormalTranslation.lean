import SlabHeat3D.CarrierSeam
import SlabHeat3D.InteriorWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable (g : 𝓢(ℝ, ℂ))

open Fin.CommRing
variable {b : ∀ n,Fin (n+1)} {X : ℝ}

theorem packet_phase_length (u v p : N → ℂ) (hp : ∀ r,‖p r‖=1) :
    cLength ((fun r => u r*p r)-(fun r => v r*p r))=cLength (u-v) := by
  simp only [cLength,cMass,Pi.sub_apply,←sub_mul,norm_mul,hp,mul_one]

/-- Fixed normal Fourier character in the trigonometric test of R6 (51).
The carrier itself may vary and need not lie on the cyclic frequency grid. -/
theorem normal_translation (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (h : ℤ) (k : ℕ → WaveCircle) :
    Tendsto (fun n => cLength (fun r : Fin (n+1) =>
      normalPacket (wrappedWindow g n) (b n) (k n) (r+h)-
      fourier h (k n)*normalPacket (wrappedWindow g n) (b n) (k n) r)) atTop (𝓝 0) := by
  let u := fun n => openPacket g n (b n).val
  let v := fun n => normalPacket (wrappedWindow g n) (b n) (k n)
  let p := fun n (r : Fin (n+1)) => fourier (r.val:ℤ) (k n)
  have unit (n : ℕ) (j : ℤ) : ‖fourier j (k n)‖=1 := Circle.norm_coe _
  change Tendsto (fun n => cLength ((fun r => v n (r+h))-(fun r => fourier h (k n)*v n r)))
    atTop (𝓝 0)
  apply packet_error_trans (v:=fun n r => u n r*p n (r+h))
  · apply (interior_window g hg hx hb h).congr
    intro n
    exact (packet_phase_length (fun r : Fin (n+1) => wrappedWindow g n (r+h-b n)) (u n)
      (fun r => p n (r+h)) (fun _ => unit n _)).symm
  apply packet_error_trans (v:=fun n r => fourier h (k n)*(u n r*p n r))
  · obtain ⟨δ,d,t⟩ := packet_interior_margin hx (packet_center_ratio (b:=fun n => (b n).val) hb)
    apply packet_far_small (2*(SchwartzMap.seminorm ℝ 2 0 g/(δ/2)^2))
    have z := ((tendsto_const_nhds (x:=|(h:ℝ)|)).div_atTop packet_layers_top).eventually_lt_const
      (half_pos d)
    filter_upwards [eventually_gt_atTop 0,t,z] with n hn m a
    exact fun r => carrier_seam_bound g hn d m.1 m.2 h
      ((div_le_iff₀ (by positivity)).mp a.le) r (k n)
  · apply (interior_window g hg hx hb 0).congr
    intro n
    simp only [Int.cast_zero,add_zero,cLength,cMass,Pi.sub_apply,v,normalPacket,p,u,
      ←mul_sub,←sub_mul,norm_mul,unit,one_mul,mul_one]
    simp_rw [norm_sub_rev (openPacket g n (b n).val _)]

end
end SlabHeat3D
