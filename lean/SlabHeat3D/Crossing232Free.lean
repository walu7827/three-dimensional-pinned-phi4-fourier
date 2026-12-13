import SlabHeat3D.Crossing232Green
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ T : ℝ} (p : 0<ν) (hl : 0<ℓ)
local notation "ρ" => cellLaw.prod waveLaw
local notation "μ(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)

include p hl in
/-- R25 (232), last equality. In normalized position the storage
coefficient is ℓ/τ and the integrated-current coefficient is 1/τ.
The average on the right uses exactly the specified reflected exit. -/
theorem free_bath232 (T : ℝ) :
    ((ℓ:ℂ)*zeroCollisionPair ν ℓ T storage231+
      (∫ u in Ioc 0 T,zeroCollisionPair ν ℓ u (current231 ν)))/(T:ℂ) =
        bathAverage ν (freeExit ν ℓ) T := by
  let B := bathDensity ν (freeExit ν ℓ)
  let E := exitFlux ν ℓ (storage231 ∘ turn232)
  let I := exitFlux ν ℓ (current231 ν ∘ turn232)
  have e := green232 p hl T storage_cont231
  have a := free_bath_integrable p ℓ T
  have st (t : ℝ) : (∫ w,(∫ u in Ioc 0 t,I (u,w)/(ℓ:ℂ)) ∂waveLaw) =
      zeroCollisionPair ν ℓ t (current231 ν) := by
    have h := green232 p hl t (current_cont231 p)
    simp_rw [integral_div]
    rw [←integral_prod_symm I h.1,show (∫ q,I q ∂(μ(t)).prod waveLaw)=_ from h.2,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')]
  have y : (∫ t in Ioc 0 T,(∫ w,B (t,w) ∂waveLaw)-(∫ w,E (t,w) ∂waveLaw)) =
      ∫ u in Ioc 0 T,zeroCollisionPair ν ℓ u (current231 ν) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,a.prod_right_ae,e.1.prod_right_ae] with t ht b j
    rw [←integral_sub b j,←st t]
    apply integral_congr_ae
    filter_upwards [ray_ae232 p hl ht.1.le] with w hw
    exact sub_eq_iff_eq_add'.mpr hw
  have ib : Integrable (fun t => ∫ w,B (t,w) ∂waveLaw) (μ(T)) := a.integral_prod_left
  have ie : Integrable (fun t => ∫ w,E (t,w) ∂waveLaw) (μ(T)) := e.1.integral_prod_left
  rw [integral_sub ib ie,←integral_prod E e.1,
    show (∫ q,E q ∂(μ(T)).prod waveLaw)=_ from e.2] at y
  rw [←y,add_sub_cancel,bathAverage]

end
end SlabHeat3D
