import SlabHeat3D.WaveFrameLaw
import SlabHeat3D.HistoryOverlap
import SlabHeat3D.HistoryMeasurable
import SlabHeat3D.MovingFrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The bilinear pairing in R13 §2, written in normalized dX dk,
with h₀ evaluated at the physical coordinate x = ℓ X. -/
def zeroCollisionPair (ν ℓ r : ℝ) (f : PacketPoint → ℂ) :=
  ∫ X in Ico (0:ℝ) 1,∫ k,f (X,k)*zeroCollisionStep ν ℓ (ℓ*X) r k ∂waveLaw

private theorem step_measurable {ν : ℝ} (hν : 0<ν) (ℓ : ℝ) :
    Measurable (fun z : ℝ × PacketPoint =>
      zeroCollisionStep ν ℓ (ℓ*z.2.1) z.1 z.2.2) :=
  face_read_measurable hν ℓ ((measurable_const.mul measurable_snd.fst).div_const _)
    measurable_snd.snd false (F:=fun z t => hitBy t z.1)
    (hit_by_measurable.comp (measurable_snd.prodMk measurable_fst.fst))
    (fun _ _ => hit_by_bound _ _)

private theorem step_product_bound {ν : ℝ} (hν : 0<ν) (ℓ r : ℝ)
    {f : PacketPoint → ℂ} {G : ℝ}
    (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤G) :
    ∀ᵐ x ∂cellLaw.prod waveLaw,‖f x*zeroCollisionStep ν ℓ (ℓ*x.1) r x.2‖≤G*(1/2) := by
  have a : ∀ᵐ x ∂cellLaw.prod waveLaw,x.1 ∈ Ico (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  filter_upwards [a] with x hx
  rw [norm_mul]
  have v := b x (Ico_subset_Icc_self hx)
  exact mul_le_mul v (face_read_bound hν _ _ _ _ (fun t => hit_by_bound t r))
    (norm_nonneg _) ((norm_nonneg _).trans v)

theorem zero_collision_pair_frame {ν : ℝ} (hν : 0<ν) (ℓ r : ℝ)
    {f : PacketPoint → ℂ} (c : Continuous f) :
    (∫ q,f (framePoint q)*zeroCollisionStep ν ℓ (ℓ*(framePoint q).1) r
      (framePoint q).2 ∂frameLaw)=zeroCollisionPair ν ℓ r f := by
  obtain ⟨G,b⟩ := packet_symbol_bounded c
  let H := fun x : PacketPoint => f x*zeroCollisionStep ν ℓ (ℓ*x.1) r x.2
  have m : Measurable H := c.measurable.mul
    ((step_measurable hν ℓ).comp (measurable_const.prodMk measurable_id))
  have i : Integrable H (cellLaw.prod waveLaw) :=
    Integrable.of_bound m.aestronglyMeasurable _ (step_product_bound hν ℓ r b)
  exact (integral_map frame_point_law.aemeasurable m.aestronglyMeasurable).symm.trans
    (by rw [frame_point_law.map_eq]; exact integral_prod H i)

theorem zero_collision_pair_integrable {ν ℓ B : ℝ} (hν : 0<ν)
    {f : PacketPoint → ℂ} (c : Continuous f) {ψ : ℝ → ℂ} (ip : IntegrableOn ψ (Ioc 0 (ℓ*B))) :
    IntegrableOn (fun r => ψ r*zeroCollisionPair ν ℓ r f) (Ioc 0 (ℓ*B)) := by
  obtain ⟨G,b⟩ := packet_symbol_bounded c
  let H := fun r (x : PacketPoint) => f x*zeroCollisionStep ν ℓ (ℓ*x.1) r x.2
  have m : Measurable (Function.uncurry H) :=
    (c.measurable.comp measurable_snd).mul (step_measurable hν ℓ)
  have v (r) : (∫ x,H r x ∂cellLaw.prod waveLaw)=zeroCollisionPair ν ℓ r f :=
    integral_prod (H r) (Integrable.of_bound
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (step_product_bound hν ℓ r b))
  have d : Measurable (fun r => ∫ x,H r x ∂cellLaw.prod waveLaw) :=
    (StronglyMeasurable.integral_prod_right (f:=H) m.stronglyMeasurable).measurable
  simp_rw [←v]
  apply (ip.norm.mul_const (G*(1/2))).mono' (ip.aestronglyMeasurable.mul d.aestronglyMeasurable)
  filter_upwards with r
  rw [Pi.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [H] using norm_integral_le_of_norm_le_const (step_product_bound hν ℓ r b)

end
end SlabHeat3D
