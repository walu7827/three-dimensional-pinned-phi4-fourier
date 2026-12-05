import SlabHeat3D.ReferenceClockAverage
import SlabHeat3D.CollisionStepIntegral
import SlabHeat3D.StepReflection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

theorem single_collision_window_integrable {ν α a b : ℝ} (p : 0<ν) (hα : 0<α)
    (ha : 0<a) (hab : a≤b) (ℓ : ℝ) :
    IntervalIntegrable (fun y => (middleWeight y:ℂ)*singleCollisionReading ν p ℓ (y/α))
      volume a b := by
  obtain ⟨C,c⟩ := single_collision_bound p ℓ
  have h : IntervalIntegrable (fun y => singleCollisionReading ν p ℓ (y/α)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply Integrable.of_bound ((single_collision_measurable p ℓ).comp
      (measurable_id.div measurable_const)).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact c _ (div_pos (ha.trans hy.1) hα)
  have w : Continuous (fun y => (middleWeight y:ℂ)) := by unfold middleWeight; fun_prop
  simpa only [mul_comm] using h.mul_continuousOn w.continuousOn

/-- R6 (43), used in the first term of R12 (99). The Hartree data
are those of each original board on the whole eventual tail. -/
theorem reference_single_collision {ν α δ b A ℓ : ℝ}
    (p : 0<ν) (hα : 0<α) (hd : 0<δ) (hb : δ≤b) (ha : 0≤A) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) :
    ∀ η : ℝ,0<η → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let c := hartreeProfile n (m n) p oneSpring (he n) hs
      ‖((ε n:ℂ)^2)*middleReading (α*ε n^2) (δ*n) (b*n) (referenceSimplex W c)-
        (∫ y in (α*δ*ℓ)..(α*b*ℓ),(middleWeight y:ℂ)*singleCollisionReading ν p ℓ (y/α))‖<η := by
  have ends := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) hl.le
  have e : (ℓ:ℂ)*clockBand (α*δ*ℓ) (α*b*ℓ) α (clockCollision ν p ℓ)=
      ∫ y in (α*δ*ℓ)..(α*b*ℓ),(middleWeight y:ℂ)*singleCollisionReading ν p ℓ (y/α) := by
    rw [clockBand,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le ends] at hy
    have pos := div_pos ((mul_pos (mul_pos hα hd) hl).trans_le hy.1) hα
    dsimp only
    rw [mul_left_comm,clock_collision_reading p hl pos]
  rw [←e]
  exact reference_clock_average p hα hd hb ha hl ε m he scale aspect

end
end SlabHeat3D
