import SlabHeat3D.BareForceParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

theorem bare_state_cont (ν : ℝ) (x : Ph) : Continuous (fun t => bareState ν t x) :=
  (decodeEnergy 1).toContinuousLinearMap.continuous.comp (continuous_iff_continuousAt.mpr
    fun t => (short_prop_deriv (shortDrift (barePeriodic ν n M) 0) (energyChart 1 x) t).continuousAt)

/-- The finite-board total derivative is continuous. The bound is
only used to integrate (78) on the fixed short interval. -/
theorem bare_parts_cont (hν : 0<ν) (h f : PacketPoint → ℂ) (X : ℝ) :
    Continuous (fun t => (∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ)+
      bareWorkPair ν h f X t n M) := by
  let F := fun x : Ph => bareQuadratic ν h X x*bareForce ν f X x
  have a : TG F := (bare_quadratic_growth ν h X).mul (bare_force_growth ν f X)
  obtain ⟨B,i,u⟩ := bare_score_bound hν a
  let g := fun t (x : Ph) => bareScore ν (bareState ν (-t) x)*F x
  have c : Continuous (fun t => ∫ x,g t x ∂bareLaw ν) := by
    apply continuous_of_dominated (bound:=B) _ (fun t => ae_of_all _ fun x => u x (-t)) i
    · filter_upwards with x
      exact (((bare_score_growth ν).1.continuous.comp
        ((bare_state_cont ν x).comp continuous_neg)).mul continuous_const)
    · intro t
      have d : TG (g t) := (bare_flow_growth ν (-t) (bare_score_growth ν)).mul a
      exact d.1.continuous.aestronglyMeasurable
  refine (c.neg.div_const (slabVolume n M:ℂ)).congr ?_
  intro t
  have d := bare_inverse_time_deriv hν a t
  unfold F at d
  simp_rw [bare_harmonic_transfer hν h X _ (bare_quartic_growth ν)
    (bare_force_growth ν f X)] at d
  exact (d.div_const (slabVolume n M:ℂ)).unique (bare_parts_deriv hν h f X t)

theorem bare_work_integrable (hν : 0<ν) (h f : PacketPoint → ℂ) (X L : ℝ) :
    IntegrableOn (fun t => bareWorkPair ν h f X t n M) (Ioc 0 L) := by
  have a := (bare_parts_cont (n:=n) (M:=M) hν h f X).integrableOn_Icc
    (μ:=volume) (a:=0) (b:=L)
  have b := (bare_integrated_pair (n:=n) (M:=M) hν h f X L).1
  apply ((a.mono_set Ioc_subset_Icc_self).sub b).congr_fun _ measurableSet_Ioc
  intro t _
  simp only [Pi.sub_apply,add_sub_cancel_left]

end
end SlabHeat3D
