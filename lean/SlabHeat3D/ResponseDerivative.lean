import SlabHeat3D.ResponseRateDual
import SlabHeat3D.ResponseRiesz
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

/-- The norm derivative of the response on one board, including
the right derivative at zero. No uniform derivative bound is used. -/
def responseVelocity (u : N → ℂ) (b : ℝ) : H :=
  responseRiesz (responseRateDual (M:=M) (ℓ:=ℓ) p he s u b)

include hn in
theorem response_velocity_cont (u : N → ℂ) :
    Continuous (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) :=
  responseRiesz.continuous.comp (response_rate_dual_cont p he s hn u)

theorem response_dual_integral (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {b : ℝ} (hb : 0≤b) :
    responseDual (M:=M) p he s hn hl hu hb=
      ∫ t in (0:ℝ)..b,responseRateDual (M:=M) (ℓ:=ℓ) p he s u t := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((response_rate_dual_cont p he s hn u).intervalIntegrable ..)]
  simp_rw [response_rate_dual_apply p he s hn]
  exact response_primitive p he hn hl hb
    (temperate_complex_mem p zero_le_one he (energy_tensor_growth W (referenceGibbs W)
      (halfSlots (responseMatrix u f))))

theorem response_vector_deriv (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {b : ℝ} (hb : 0≤b) :
    HasDerivWithinAt (responseVector (M:=M) p he s hn hl hu)
      (responseVelocity (M:=M) (ℓ:=ℓ) p he s u b) (Ici 0) b := by
  let l := responseRateDual (M:=M) (ℓ:=ℓ) p he s u
  have c : Continuous l := response_rate_dual_cont p he s hn u
  have d := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=b)
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have v := responseRiesz.hasFDerivAt.comp_hasDerivAt b d
  apply v.hasDerivWithinAt.congr_of_mem _ hb
  intro t ht
  change _=responseRiesz (∫ r in (0:ℝ)..t,l r)
  unfold l
  rw [←response_dual_integral p he s hn hl hu ht]
  change responseRiesz (responseDual (M:=M) p he s hn hl hu (le_max_right t 0))=_
  have eq (b : ℝ) (h : 0≤b) (a : b=t) :
      responseDual (M:=M) p he s hn hl hu h=responseDual (M:=M) p he s hn hl hu ht := by
    subst b; rfl
  rw [eq _ _ (max_eq_left ht)]

theorem response_vector_cont (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) :
    ContinuousOn (responseVector (M:=M) p he s hn hl hu) (Ici 0) :=
  fun _ hb => (response_vector_deriv p he s hn hl hu hb).continuousWithinAt

end
end SlabHeat3D
