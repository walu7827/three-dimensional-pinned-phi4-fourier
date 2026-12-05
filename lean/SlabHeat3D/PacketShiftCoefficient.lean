import SlabHeat3D.PacketPosition
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}

/-- One normal shift and one output coefficient. The scalar d carries
the transverse character and the input polarization component. -/
theorem shifted_coefficient_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (k : WaveCircle) (h : ℤ) {a : ℝ → ℂ} (ha : Continuous a)
    {d : ℕ → ℂ} {D : ℂ} (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun n => cLength (fun r : Fin (n+1) =>
      a (rowPosition r)*d n*normalPacket (wrappedWindow g n) (b n) k (r+h)-
      a X*(fourier h k*D)*normalPacket (wrappedWindow g n) (b n) k r)) atTop (𝓝 0) := by
  let v := fun n => normalPacket (wrappedWindow g n) (b n) k
  let u := fun n (r : Fin (n+1)) => a (rowPosition r)*d n*v n (r+h)
  let w := fun n (r : Fin (n+1)) => a (rowPosition r)*d n*(fourier h k*v n r)
  let y := fun n (r : Fin (n+1)) => a X*(fourier h k*d n)*v n r
  let z := fun n (r : Fin (n+1)) => a X*(fourier h k*D)*v n r
  change Tendsto (fun n => cLength (u n-z n)) atTop (𝓝 0)
  apply packet_error_trans (v:=w)
  · obtain ⟨C,cp,c⟩ := position_coefficient_bound ha
    have t := (hd.norm.const_mul C).mul (normal_translation g hg hx hb h (fun _ => k))
    rw [mul_zero] at t
    apply squeeze_zero (fun _ => coeff_nonneg _) _ t
    intro n
    apply packet_diag_bound (mul_nonneg cp (norm_nonneg _))
    intro r
    simp only [Pi.sub_apply,u,w,←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (c _ (row_position_mem r)) (norm_nonneg _)) (norm_nonneg _)
  apply packet_error_trans (v:=y)
  · have t := (hd.const_mul (fourier h k)).norm.mul (packet_position_limit g hg hx hb (fun _ => k) ha)
    rw [mul_zero] at t
    apply t.congr
    intro n
    rw [←length_mul]
    congr 1
    funext r
    simp only [Pi.sub_apply,w,y,v]
    ring
  · have t := ((hd.const_mul (fourier h k)).const_mul (a X)).sub_const (a X*(fourier h k*D))
    rw [sub_self] at t
    have l := t.norm
    rw [norm_zero] at l
    apply l.congr'
    filter_upwards [wrapped_unit g hg] with n hn
    have e : cLength (v n)=1 := packet_normal_unit hn _ _
    change ‖a X*(fourier h k*d n)-a X*(fourier h k*D)‖=_
    rw [←mul_one ‖_‖,←e,←length_mul]
    congr 1
    funext r
    simp only [Pi.sub_apply,y,z,sub_mul]

end
end SlabHeat3D
