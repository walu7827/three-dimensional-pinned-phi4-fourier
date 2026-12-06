import SlabHeat3D.ExitDelay
import SlabHeat3D.TimeSourceField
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

local notation "V(" t ")" => Measure.prod W(t) waveLaw

def delayedFlux (ν ℓ : ℝ) (F : ℝ × PacketPoint → ℂ) (b : ℝ) (q : ℝ × SlabWave) :=
  if b<q.1 then exitFlux ν ℓ (fun x => F (b,x)) (q.1-b,q.2) else 0

theorem delayed_flux_meas (ν ℓ : ℝ) {F : ℝ × PacketPoint → ℂ} (m : Measurable F) :
    Measurable (Function.uncurry (delayedFlux ν ℓ F)) := by
  have a : Measurable (fun z : ℝ × ℝ × SlabWave => max ((z.2.1-z.1)/ℓ) 0) :=
    ((measurable_snd.fst.sub measurable_fst).div_const ℓ).max measurable_const
  have x : Measurable (fun z : ℝ × ℝ × SlabWave => exitPoint z.2.2) :=
    exit_point_meas.comp measurable_snd.snd
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd.fst)
    (((exit_factor_meas ν).comp measurable_snd.snd).mul
      ((ray_energy_meas ν false a x).complex_ofReal.mul
        (m.comp (measurable_fst.prodMk (slab_ray_meas ν false a x))))) measurable_const

theorem delayed_flux_integrable (p : 0<ν) (hl : 0<ℓ) {F : ℝ × PacketPoint → ℂ}
    (m : Measurable F) (i : Integrable F (Measure.prod W(T) ρ)) :
    Integrable (Function.uncurry (delayedFlux ν ℓ F)) (Measure.prod W(T) V(T)) := by
  have a := (delayed_flux_meas ν ℓ m).stronglyMeasurable
  have h : ∀ᵐ b ∂W(T), Integrable (delayedFlux ν ℓ F b) V(T) ∧
      (∫ q,‖delayedFlux ν ℓ F b q‖ ∂V(T))≤ℓ*((1/2)*(∫ x,‖F (b,x)‖ ∂ρ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,i.prod_right_ae] with b hb u
    have a' : Measurable (fun x => F (b,x)) := m.comp (measurable_const.prodMk measurable_id)
    have k := exit_green_integral p hl (T-b) a' u
    have d := exit_delay_integral (T:=T) hb.1.le k.1
    refine ⟨d.1,le_trans (le_of_eq ?_) k.2.1⟩
    refine Eq.trans ?_ (exit_delay_integral (T:=T) hb.1.le k.1.norm).2
    apply integral_congr_ae
    exact ae_of_all _ fun q => by by_cases t : b<q.1 <;> simp [delayedFlux,t]
  apply (integrable_prod_iff a.aestronglyMeasurable).mpr
  refine ⟨h.mono fun _ e => e.1,?_⟩
  apply ((i.norm.integral_prod_left.const_mul (1/2:ℝ)).const_mul ℓ).mono'
    (a.norm.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [h] with b e
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact e.2

/-- Integrate the outgoing Duhamel term over observation time first, as in R1.
The bulk collision representative is needed only almost everywhere. -/
theorem delayed_flux_read (p : 0<ν) (hl : 0<ℓ) {S : ℝ} (ht : T≤S)
    {h : ParityTimeSpace S} {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p h F) :
    Integrable (Function.uncurry (delayedFlux ν ℓ F)) (Measure.prod W(T) V(T)) ∧
    (∫ q,(∫ b in Ioc 0 T,delayedFlux ν ℓ F b q) ∂V(T))=
      (ℓ:ℂ)*(∫ b in Ioc 0 T,responsePair (faceDrive p ℓ (T-b)) (h b)) := by
  have sub : Ioc 0 T ⊆ Ioc 0 S := Ioc_subset_Ioc le_rfl ht
  have r := e.2.1.integrableOn (s:=Ioc 0 T ×ˢ univ)
  rw [IntegrableOn,←Measure.prod_restrict,Measure.restrict_restrict_of_subset sub,
    Measure.restrict_univ] at r
  have i := delayed_flux_integrable p hl e.1 r
  refine ⟨i,(integral_integral_swap (f:=delayedFlux ν ℓ F) i).symm.trans ?_⟩
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,r.prod_right_ae,
    ae_mono (Measure.restrict_mono sub le_rfl) e.2.2] with b hb k v
  have m : Measurable (fun x => F (b,x)) := e.1.comp (measurable_const.prodMk measurable_id)
  have a := exit_green_integral p hl (T-b) m k
  refine (exit_delay_integral (T:=T) hb.1.le a.1).2.trans (a.2.2.trans ?_)
  rw [faceDrive,joint_collision_exchange,responsePair]
  apply congrArg ((ℓ:ℂ)*·)
  apply integral_congr_ae
  filter_upwards [v,forward_cumulative_ae p ℓ (T-b)] with x u w
  rw [w,u]

end
end SlabHeat3D
