import SlabHeat3D.Poly211Weights
import SlabHeat3D.ClockWeights
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
open scoped ContDiff

theorem phase_smooth211 (B η : ℝ) : ContDiff ℝ ∞ (fun r => portPhase η (B-r)) := by
  unfold portPhase
  have c : ContDiff ℝ ∞ (fun r : ℝ => η*(B-r)) := by fun_prop
  have t : ContDiff ℝ ∞ (fun r : ℝ => ((η*(B-r):ℝ):ℂ)) := Complex.ofRealCLM.contDiff.comp c
  fun_prop

/-- R24 after (212). Only the two short endpoint intervals cost L² mass. -/
theorem smooth_weight211 {B δ : ℝ} (hb : 0<B) (η : ℝ) (h : 0<δ) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 B ∧
      (∫ r in (0:ℝ)..B, ‖portPhase η (B-r)-g r‖^2)<δ := by
  let d := min (B/4) (δ/4)
  have hd : 0<d := lt_min (by linarith) (by linarith)
  have db : d≤B/4 := min_le_left ..
  have de : d≤δ/4 := min_le_right ..
  let b : ContDiffBump (B/2) := ⟨B/2-d,B/2-d/2,by linarith,by linarith⟩
  let w := fun r => portPhase η (B-r)
  let g := fun r => b r • w r
  have cw : ContDiff ℝ ∞ w := phase_smooth211 B η
  have cb : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have cg : ContDiff ℝ ∞ g := cb.smul cw
  have t : tsupport g ⊆ Metric.closedBall (B/2) (B/2-d/2) :=
    (tsupport_smul_subset_left (⇑b) w).trans b.tsupport_eq.subset
  refine ⟨g,cg,(isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) t,?_,?_⟩
  · intro r hr
    have u := t hr
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at u
    exact ⟨by linarith [u.1],by linarith [u.2]⟩
  let f := fun r => ‖w r-g r‖^2
  have c : Continuous f := (cw.continuous.sub cg.continuous).norm.pow 2
  have bound (r : ℝ) : f r≤1 := by
    have e : w r-g r=(1-b r) • w r := by rw [sub_smul,one_smul]
    have u : ‖w r‖=1 := port_phase_unit _ _
    have l : 0≤1-b r := sub_nonneg.mpr b.le_one
    simp only [f,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg l,u,mul_one]
    exact (sq_le_one_iff₀ l).mpr (by linarith [b.nonneg (x:=r)])
  have edge (x y : ℝ) (xy : x≤y) : (∫ r in x..y,f r)≤y-x := by
    simpa using intervalIntegral.integral_mono_on xy (c.intervalIntegrable (μ:=volume) x y)
      (intervalIntegrable_const (c:=(1:ℝ))) (fun r _ => bound r)
  have mid : (∫ r in d..B-d,f r)=0 := by
    rw [←intervalIntegral.integral_zero (a:=d) (b:=B-d) (μ:=volume)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by linarith : d≤B-d)] at hr
    have v : b r=1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -(B/2-d)≤_ ∧ _≤B/2-d
      constructor <;> linarith [hr.1,hr.2])
    simp [f,g,v]
  change (∫ r in (0:ℝ)..B,f r)<δ
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 d)
    (c.intervalIntegrable d B),←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable d (B-d)) (c.intervalIntegrable (B-d) B),mid]
  linarith [edge 0 d hd.le,edge (B-d) B (by linarith)]

end
end SlabHeat3D.EulerSum
