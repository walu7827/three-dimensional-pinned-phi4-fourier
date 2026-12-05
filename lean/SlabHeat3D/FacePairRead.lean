import SlabHeat3D.FaceShiftRead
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

private theorem field_exchange {ρ : Measure ℝ} [SFinite ρ] {w : ℝ → ℂ} (i : Integrable w ρ)
    {F : ℝ × PacketPoint → ℂ} (m : Measurable F) (d : ∀ q,‖F q‖≤1/2) (f : H) :
    (∫ a,w a*(∫ x,F (a,x)*f x ∂μ) ∂ρ)=(∫ x,(∫ a,w a*F (a,x) ∂ρ)*f x ∂μ) := by
  let G := fun a x => F (a,x)*(w a*f x)
  have j : Integrable (Function.uncurry G) (ρ.prod μ) :=
    (i.mul_prod ((Lp.memLp f).integrable (by norm_num))).bdd_mul m.aestronglyMeasurable
      (ae_of_all _ d)
  refine Eq.trans ?_ ((integral_integral_swap (f:=G) j).trans ?_)
  · apply integral_congr_ae
    filter_upwards with a
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  · apply integral_congr_ae
    filter_upwards with x
    rw [←integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun a => by dsimp only [G]; ring)

theorem face_pair_read (p : 0<ν) (hl : 0<ℓ) (n : ℕ) (hz : 0≤z) (hd : 0<δ) (hB : δ≤B)
    {b : ℝ} (hb : 0≤b) {Z : ℝ → H}
    (action : ∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (Z η))
    (f : H) :
    (∫ η,faceAngularDensity n z δ B η*portPhase (η/ℓ) b*responsePair (Z η) f)=
      ∫ r in Ioc 0 (ℓ*B),faceTail ℓ (z*n) δ B (r+b)*
        responsePair (jointCollision p (forwardCumulative ν ℓ r)) f := by
  have left := field_exchange (shifted_density_mem n hz hd hB ℓ b) (face_phase_meas p ℓ)
    (fun q => face_impact_bound p ℓ q.1 ℓ q.2 true) (jointCollision p f)
  have right := field_exchange (ρ:=volume.restrict (Ioc 0 (ℓ*B)))
    (face_tail_integrable ℓ (z*n) δ B b (ℓ*B)) (forward_history_meas p ℓ)
    (forward_history_bound p ℓ) (jointCollision p f)
  refine Eq.trans ?_ (left.trans (Eq.trans ?_ (right.symm.trans ?_)))
  · apply integral_congr_ae
    filter_upwards with η
    have u := face_phase_mem p ℓ η
    rw [(joint_collision_iff p u _).mp (action η),joint_collision_exchange]
    exact congrArg (_ * ·) (integral_congr_ae (u.coeFn_toLp.mul (EventuallyEq.refl _ _)))
  · apply integral_congr_ae
    filter_upwards [frequency_regular] with x hx
    rw [face_shift_read p hl n hz hd hB hb (x:=x) (Ioo_subset_Icc_self hx.1)]
  · apply integral_congr_ae
    filter_upwards with r
    rw [joint_collision_exchange]
    exact congrArg (_ * ·) (integral_congr_ae
      ((forward_cumulative_ae p ℓ r).symm.mul (EventuallyEq.refl _ _)))

end
end SlabHeat3D
