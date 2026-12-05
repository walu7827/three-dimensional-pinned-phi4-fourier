import SlabHeat3D.FaceResponseClock
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- Exchange the window and one time on the triangle 0 < r ≤ ℓ h.
Both uses below retain the endpoints of the cumulative impact rule. -/
theorem face_triangle_swap (hl : 0<ℓ) {w : ℝ → ℂ} (cw : Continuous w)
    {F : ℝ → ℝ → ℂ} (m : Measurable (Function.uncurry F))
    {C : ℝ} (cp : 0≤C)
    (b : ∀ r t,r ∈ Icc 0 (ℓ*B) → t ∈ Icc 0 (ℓ*B) → ‖F r t‖≤C) :
    IntegrableOn (fun h => w h*(∫ r in Ioc 0 (ℓ*h),F r (ℓ*h-r))) (Ioc δ B) ∧
    (∫ r in Ioc 0 (ℓ*B),∫ h in Ioc δ B,w h*(if r≤ℓ*h then F r (ℓ*h-r) else 0))=
      ∫ h in Ioc δ B,w h*(∫ r in Ioc 0 (ℓ*h),F r (ℓ*h-r)) := by
  let G := fun r h => w h*(if r≤ℓ*h then F r (ℓ*h-r) else 0)
  let a := volume.restrict (Ioc 0 (ℓ*B))
  let d := volume.restrict (Ioc δ B)
  have i : Integrable (Function.uncurry G) (a.prod d) := by
    have v : Integrable w d := cw.integrableOn_Ioc
    have e : Integrable (fun _ : ℝ => C) a := integrable_const _
    apply (e.mul_prod v.norm).mono'
    · have u : Measurable (fun q : ℝ × ℝ => F q.1 (ℓ*q.2-q.1)) := m.comp (measurable_fst.prodMk
        ((measurable_const.mul measurable_snd).sub measurable_fst))
      exact ((cw.measurable.comp measurable_snd).mul (Measurable.ite
        (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
        u measurable_const)).aestronglyMeasurable
    · have s : ∀ᵐ r ∂a,r ∈ Ioc 0 (ℓ*B) := ae_restrict_mem measurableSet_Ioc
      have t : ∀ᵐ h ∂d,h ∈ Ioc δ B := ae_restrict_mem measurableSet_Ioc
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae s,
        Measure.quasiMeasurePreserving_snd.ae t] with q hr hh
      change ‖G q.1 q.2‖≤C*‖w q.2‖
      unfold G
      rw [mul_comm C,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      split
      next h =>
        exact b _ _ ⟨hr.1.le,hr.2⟩ ⟨sub_nonneg.mpr h,(sub_le_self _ hr.1.le).trans (mul_le_mul_of_nonneg_left hh.2 hl.le)⟩
      next => simpa using cp
  suffices e : (fun h => ∫ r,G r h ∂a) =ᵐ[d]
      (fun h => w h*(∫ r in Ioc 0 (ℓ*h),F r (ℓ*h-r))) from
    ⟨i.integral_prod_right.congr e,(integral_integral_swap (f:=G) i).trans (integral_congr_ae e)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  have t := mul_le_mul_of_nonneg_left hh.2 hl.le
  have s : Ioc 0 (ℓ*B) ∩ Iic (ℓ*h)=Ioc 0 (ℓ*h) := by
    ext r
    simp only [mem_inter_iff,mem_Ioc,mem_Iic]
    exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,u.2.trans t⟩,u.2⟩⟩
  change (∫ r in Ioc 0 (ℓ*B),G r h)=_
  unfold G
  rw [integral_const_mul]
  exact congrArg (w h * ·) ((setIntegral_indicator (μ:=volume) (s:=Ioc 0 (ℓ*B))
    (f:=fun r => F r (ℓ*h-r)) (measurableSet_Iic (a:=ℓ*h))).trans (by rw [s]))

end
end SlabHeat3D
