import SlabHeat3D.DrivenExit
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

/-- Bulk Duhamel equation of R1 at a=1, on the same horizon as the trace. -/
theorem driven_bulk (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (hb : 0≤B) :
    ∀ᵐ t ∂W(ℓ*B), (drivenTime p ℓ B t : H)=zeroCollisionVector ν ℓ t-
      ∫ b in Ioc 0 t,rayTransport p false ((t-b)/ℓ) (jointCollision p (drivenTime p ℓ B b)) := by
  let h := drivenTime p ℓ B
  let g := timeVolterra p ℓ (ℓ*B) false h
  have a : h+g=timeFree p ℓ B := driven_time_eq p hl hb
  have v := time_volterra_forward p hl h (y:=fun b => (h b : H)) (EventuallyEq.refl _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Lp.coeFn_add h g,v,time_free_ae p hl B] with t ht e u k
  rw [a] at e
  have f : (h t : H)+(g t : H)=zeroCollisionVector ν ℓ t :=
    (congrArg (fun x : slabParity => (x : H)) e.symm).trans k
  have r := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t)
    (fun b => rayTransport p false ((t-b)/ℓ) (jointCollision p (h b))) t
  simp only [sub_sub_cancel,sub_self,sub_zero,intervalIntegral.integral_of_le ht.1.le] at r
  apply eq_sub_of_add_eq
  exact (congrArg ((h t : H)+·) (u.trans r).symm).trans f

/-- R1 (11) at the required a=1. First integrate over the bath observation
time. The sign comes from J₀−J₁ and ℓ from the physical volume element. -/
theorem bath_difference (p : 0<ν) (hl : 0<ℓ) {S : ℝ} (ht : T≤S)
    {h : ParityTimeSpace S} {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p h F) :
    Integrable (bathDensity ν (drivenExit ν ℓ F)) V(T) ∧
    bathAverage ν (freeExit ν ℓ) T-bathAverage ν (drivenExit ν ℓ F) T=
      (-(ℓ:ℂ)/(T:ℂ))*(∫ b in Ioc 0 T,responsePair (faceDrive p ℓ (T-b)) (h b)) := by
  obtain ⟨i,k⟩ := delayed_flux_read p hl ht e
  have a := free_bath_integrable p ℓ T
  have u : bathDensity ν (drivenExit ν ℓ F) =ᵐ[V(T)]
      (fun q => bathDensity ν (freeExit ν ℓ) q + ∫ b in Ioc 0 T,delayedFlux ν ℓ F b q) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with q w
    exact driven_density ν ℓ F q w.2
  have d := (a.add i.integral_prod_right).congr u.symm
  refine ⟨d,?_⟩
  have j : Integrable (fun q => ∫ b in Ioc 0 T,delayedFlux ν ℓ F b q) V(T) := i.integral_prod_right
  unfold bathAverage
  rw [←integral_prod _ a,←integral_prod _ d,integral_congr_ae u,
    integral_add a j,k]
  ring

theorem driven_bath_formula (p : 0<ν) (hl : 0<ℓ) {B : ℝ} (ht : T≤ℓ*B)
    {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p (drivenTime p ℓ B) F) :
    bathAverage ν (freeExit ν ℓ) T-bathAverage ν (drivenExit ν ℓ F) T=
      (-(ℓ:ℂ)/(T:ℂ))*(∫ b in Ioc 0 T,∫ x,zeroCollisionStep ν ℓ (ℓ*x.1) (T-b)
        (reflectNormal x.2) * (jointCollision p (drivenTime p ℓ B b)) x ∂ρ) := by
  rw [(bath_difference p hl ht e).2]
  apply congrArg ((-(ℓ:ℂ)/(T:ℂ))*·)
  apply integral_congr_ae
  filter_upwards with b
  rw [faceDrive,joint_collision_exchange,responsePair]
  apply integral_congr_ae
  filter_upwards [forward_cumulative_reverse p hl (T-b)] with x u
  rw [u]

end
end SlabHeat3D
