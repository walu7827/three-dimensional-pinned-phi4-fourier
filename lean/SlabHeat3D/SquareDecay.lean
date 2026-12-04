import SlabHeat3D.FrameIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def squareCost (s L : ℝ) :=
  1+|stripCost s (L/2) (L/1024- -(L/1024)) 1 1 25|+
    4*(L/128/s)⁻¹*(1+2*(L/1024))*(2*(L/1024))

theorem square_cost_pos {s L : ℝ} (hs : 0<s) (p : 0<L) : 0<squareCost s L := by
  unfold squareCost
  positivity

theorem SquarePatch.integrable {F : Direction → ℝ} {s ρ L : ℝ} {y o e n : Direction} {j : Bool}
    (H : SquarePatch F s y ρ o e n j L) {w : Direction → ℂ} (hw : ContDiff ℝ 1 w)
    (sub : tsupport w ⊆ Metric.closedBall o (L/1024)) (τ : ℝ) :
    Integrable (fun p => carrier τ (F p)*w p) := by
  have cp : HasCompactSupport w := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) sub
  have sm : ContDiff ℝ 1 (carrier τ) := by
    unfold carrier
    change ContDiff ℝ 1 (fun x : ℝ => Complex.exp (Complex.ofRealCLM (-τ*x)*Complex.I))
    fun_prop
  have k := smooth_product (b := fun p => carrier τ (F p)) hw (by
    intro p hp
    obtain ⟨x,q,rfl⟩ := frame_coordinates H.axes o p
    have a := sub hp
    rw [Metric.mem_closedBall,dist_eq_norm,frame_norm H.axes,max_le_iff] at a
    have b : L/1024≤L := by linarith only [H.pos]
    exact sm.contDiffAt.comp _ (((H.patch.jets _ (H.room x q (a.1.trans b) (a.2.trans b))).smooth).of_le
      (by simp)))
  simp_rw [mul_comm (carrier τ _)]
  exact k.continuous.integrable_of_hasCompactSupport cp.mul_right

theorem square_decay {F : Direction → ℝ} {s ρ L τ Z : ℝ} {y o e n : Direction} {j : Bool}
    (H : SquarePatch F s y ρ o e n j L) (hs : 0<s) (ht : 1≤τ) (hz : 0≤Z)
    {w : Direction → ℂ} (hw : PlaneWeight w Z Z)
    (sub : tsupport w ⊆ Metric.closedBall o (L/1024)) :
    ‖∫ p, carrier τ (F p)*w p‖≤squareCost s L*Z*τ^(-((2:ℝ)/3)) := by
  have p := H.pos
  have t : 0<τ := by linarith
  have i := H.integrable hw.smooth sub τ
  have zero (v : Direction) (h : L/1024<‖v-o‖) : carrier τ (F v)*w v=0 := by
    have a : v ∉ tsupport w := fun hv => h.not_ge (by
      simpa [Metric.mem_closedBall,dist_eq_norm] using sub hv)
    rw [image_eq_zero_of_notMem_tsupport a,mul_zero]
  have hh : -(L/1024)≤L/1024 := by linarith
  let D := 4*(L/128/s)⁻¹*(1+2*(L/1024))*(2*(L/1024))
  have d : 0≤D := by unfold D; positivity
  rcases le_or_gt (L/64) |s*dir F n (frame o e n 0 0)| with big|small
  · rw [frame_integral H.axes (by positivity) (r := L/1024) (by positivity) i zero
      (fun _ => 0) (by simp)]
    have a := (weighted_away_decay (o := o) hh hh t (by positivity : 0<L/128/s) H.patch
      (fun x hx q hq => H.room x q ((abs_le.mpr hx).trans (by linarith))
        ((abs_le.mpr hq).trans (by linarith)))
      (fun _ hx _ hq => H.far_field hs big (abs_le.mpr hx) (abs_le.mpr hq)) hw).2
    simp only [levelPath,zero_smul,add_zero]
    apply a.trans
    have b : τ⁻¹≤τ^(-((2:ℝ)/3)) := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    have le : D≤squareCost s L := by
      change D≤1+|_|+D
      exact le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right le hz) b
      (by positivity) (mul_nonneg (square_cost_pos hs p).le hz))
    unfold D
    rw [mul_inv]
    exact le_of_eq (by ring)
  · obtain ⟨g,seg,room,inside⟩ := H.strip_graph hs small
    rw [frame_integral H.axes (by positivity) (by positivity : 0≤L/2) i zero g room]
    apply (weighted_strip_decay hh ht (by positivity) hs hz hz H.patch seg inside hw).2.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    let C := stripCost s (L/2) (L/1024- -(L/1024)) 1 1 25
    have le : C≤squareCost s L := by
      change C≤1+|C|+D
      linarith only [d,le_abs_self C]
    apply le_trans _ (mul_le_mul_of_nonneg_right le hz)
    unfold C stripCost leadingCost comparisonCost
    exact le_of_eq (by ring)

end Dispersion

end
end SlabHeat3D
