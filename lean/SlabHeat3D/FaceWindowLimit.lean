import SlabHeat3D.FaceTimeWindow
import SlabHeat3D.FaceSlopeLimit
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

private theorem time_read_bound (p : 0<ν) (hl : 0<ℓ) {y : ℝ → H} (o : y 0=0)
    (gap : ∀ a b : ℝ,0≤a → 0≤b → ‖y b-y a‖≤responseCost ν ℓ*Real.sqrt |b-a|)
    {h : ℝ} (a : 0<h) (b : h≤B) :
    ‖faceTimeRead p ℓ y h‖≤
      (‖jointCollision p‖*(1/2)*(responseCost ν ℓ*Real.sqrt (ℓ*B)))*(ℓ*B) := by
  have t := mul_le_mul_of_nonneg_left b hl.le
  have u := mul_pos hl a
  have d := response_cost_nonneg ν ℓ
  apply le_trans (norm_integral_le_of_norm_le_const (C:=
    ‖jointCollision p‖*(1/2)*(responseCost ν ℓ*Real.sqrt (ℓ*B))) ?_)
  · rw [Measure.real,Measure.restrict_apply_univ,←Measure.real,Real.volume_real_Ioc,sub_zero,
      max_eq_left u.le]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have v := gap 0 r le_rfl hr.1.le
    rw [o,sub_zero,sub_zero,abs_of_pos hr.1] at v
    exact (response_pair_bound _ _).trans (mul_le_mul (face_drive_bound p ℓ _)
      (v.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hr.2.trans t)) d))
      (norm_nonneg _) (by positivity))

/-- R12 §6, last replacement. The threshold is independent of the
response, and the prefactor of the high return is untouched. -/
theorem face_window_limit (p : 0<ν) (hl : 0<ℓ) (hd : 0<δ) (B α : ℝ)
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop,∀ y : ℝ → H,Continuous y → y 0=0 →
      (∀ a b : ℝ,0≤a → 0≤b → ‖y b-y a‖≤responseCost ν ℓ*Real.sqrt |b-a|) →
      dist (-((ε n:ℂ)^2*((n:ℂ)+1))*
        (∫ h in Ioc δ B,tentSlope ℓ (α*ε n^2*n) h*faceTimeRead p ℓ y h))
        (∫ h in Ioc δ B,faceSlope ℓ α h*faceTimeRead p ℓ y h)<r := by
  let L := ‖jointCollision p‖*(1/2)*(responseCost ν ℓ*Real.sqrt (ℓ*B))*(ℓ*B)
  let C := |L|+1
  let m := (volume.restrict (Ioc δ B)).real univ
  have cm : 0≤m := ENNReal.toReal_nonneg
  have cp : 0<C := by unfold C; positivity
  let q := r/(C*(m+1))
  have qp : 0<q := by unfold q; positivity
  filter_upwards [face_slope_limit ℓ α δ B he scale qp] with n e
  intro y c o gap
  let a := -((ε n:ℂ)^2*((n:ℂ)+1))
  let w := fun h => a*tentSlope ℓ (α*ε n^2*n) h
  have cw : Continuous w := continuous_const.mul (tent_slope_cont ..)
  have i := (face_time_window p hl hd B c cw).1
  have j := (face_time_window p hl hd B c (face_slope_cont ℓ α)).1
  rw [dist_eq_norm,←integral_const_mul]
  simp_rw [←mul_assoc (-((ε n:ℂ)^2*((n:ℂ)+1)))]
  change ‖(∫ h in Ioc δ B,w h*faceTimeRead p ℓ y h)-
    (∫ h in Ioc δ B,faceSlope ℓ α h*faceTimeRead p ℓ y h)‖<r
  rw [←integral_sub i j]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=q*C) ?_)
  · calc
      q*C*m < q*C*(m+1) := mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos qp cp)
      _ = r := by rw [mul_assoc]; exact div_mul_cancel₀ _ (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    rw [←sub_mul,norm_mul]
    have t : ‖faceTimeRead p ℓ y h‖≤C :=
      (time_read_bound p hl o gap (hd.trans hh.1) hh.2).trans
        ((le_abs_self L).trans (lt_add_one _).le)
    exact mul_le_mul (e h ⟨hh.1.le,hh.2⟩).le t (norm_nonneg _) qp.le

end
end SlabHeat3D
