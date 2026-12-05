import SlabHeat3D.BulkRayIntegral
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

def collisionRay (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (t : ℝ) (q : ℝ × PacketPoint) :=
  let a := max ((t-q.1)/ℓ) 0
  (rayEnergy ν false a q.2:ℂ)*F (q.1,slabRay ν false a q.2)

/-- A single characteristic formula on the interior and the outgoing faces.
The latter are null sets for dX dk, so the explicit ray formula matters. -/
def drivenCharacteristic (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (t : ℝ) (x : PacketPoint) :=
  zeroCollisionStep ν ℓ (ℓ*x.1) t x.2 - ∫ b in Ioc 0 t,collisionRay ν ℓ F t (b,x)

theorem characteristic_exit (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (q : ℝ × SlabWave) :
    drivenCharacteristic ν ℓ F q.1 (exitPoint q.2)=drivenExit ν ℓ F q := by
  rw [drivenCharacteristic,integral_Ioc_eq_integral_Ioo]
  rfl

private theorem source_time_integrable (p : 0<ν) (ℓ : ℝ) {t : ℝ} (ht : t≤T)
    (h : ParityTimeSpace T) :
    Integrable (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b))) W(t) := by
  have a := ((Lp.memLp h).continuousLinearMap_comp slabParity.subtypeL).continuousLinearMap_comp
    (jointCollision p)
  have b := (a.integrable (by norm_num)).mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl)
  have u : Continuous (fun r : ℝ => (t-r)/ℓ) := by fun_prop
  have m := (ray_transport_joint p false).comp_aestronglyMeasurable
    (u.aestronglyMeasurable.prodMk b.aestronglyMeasurable)
  apply b.norm.mono' m
  filter_upwards with r
  exact ((rayTransport p false _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (ray_transport_norm p false _) (norm_nonneg _)).trans_eq (one_mul _))

private theorem ray_field (p : 0<ν) (hl : 0<ℓ) {t : ℝ} (ht : t≤T)
    {h : ParityTimeSpace T} {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p h F) :
    Integrable (collisionRay ν ℓ F t) (Measure.prod W(t) ρ) ∧
    ⇑(∫ b in Ioc 0 t,rayTransport p false ((t-b)/ℓ) (jointCollision p (h b))) =ᵐ[ρ]
      fun x => ∫ b in Ioc 0 t,collisionRay ν ℓ F t (b,x) := by
  apply bulk_ray_integral (source_time_integrable p ℓ ht h)
  · have a : Measurable (fun q : ℝ × PacketPoint => max ((t-q.1)/ℓ) 0) := by fun_prop
    exact (ray_energy_meas ν false a measurable_snd).complex_ofReal.mul
      (e.1.comp (measurable_fst.prodMk (slab_ray_meas ν false a measurable_snd)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) e.2.2] with b hb u
    have v := div_nonneg (sub_nonneg.mpr hb.2) hl.le
    filter_upwards [ray_transport_ae p false v (jointCollision p (h b)),
      (slab_ray_law p v false).quasiMeasurePreserving.ae u] with x a k
    rw [a,collisionRay]
    simp only [max_eq_left v,k]

theorem characteristic_bulk (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (hb : 0≤B)
    {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p (drivenTime p ℓ B) F) :
    ∀ᵐ t ∂W(ℓ*B), ∀ᵐ x ∂ρ,
      Integrable (fun b => collisionRay ν ℓ F t (b,x)) W(t) ∧
      (drivenTime p ℓ B t : H) x=drivenCharacteristic ν ℓ F t x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,driven_bulk p hl hb] with t ht k
  obtain ⟨i,u⟩ := ray_field p hl ht.2 e
  let A := ∫ b in Ioc 0 t,rayTransport p false ((t-b)/ℓ) (jointCollision p (drivenTime p ℓ B b))
  filter_upwards [i.prod_left_ae,u,zero_collision_vector_ae p ℓ t,
    Lp.coeFn_sub (zeroCollisionVector ν ℓ t) A] with x j a b d
  refine ⟨j,?_⟩
  change (drivenTime p ℓ B t : H)=zeroCollisionVector ν ℓ t-A at k
  rw [k,d,Pi.sub_apply,b,drivenCharacteristic]
  exact congrArg (_-·) a

end
end SlabHeat3D
