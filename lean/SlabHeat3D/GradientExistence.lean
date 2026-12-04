import SlabHeat3D.GradientBarrier
import SlabHeat3D.Localization

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff
variable {T : ℝ}

/-- The compensated path has the drift as derivative even at either
endpoint, with no differentiability requirement on the drive. -/
theorem gradient_record_deriv {f : Ph → Ph} {w X : ℝ → Ph}
    (hf : Continuous f) (hx : IsRecord f w (w 0) T X)
    {t : ℝ} (ht : t ∈ W T) :
    HasDerivWithinAt (fun s => X s-w s) (f (X t)) (W T) t := by
  have hT := ht.1.trans ht.2
  let F := fun u : ℝ => f (X (projIcc 0 T hT u))
  have hF : Continuous F := (continuousOn_iff_continuous_restrict.mp
    (hf.comp_continuousOn hx.1)).comp continuous_projIcc
  have eqF (u) (hu : u ∈ W T) : F u=f (X u) := by simp [F,projIcc_of_mem _ hu]
  have a := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t)
    (hF.intervalIntegrable ..) hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  rw [eqF t ht] at a
  apply a.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  rw [hx.2 s hs,show ∀ y : Ph,w 0+y+(w s-w 0)-w s=y from fun y => by abel]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  exact fun v hv => (eqF v ⟨hv.1,hv.2.trans hs.2⟩).symm

variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h

include hg he hc hh in
/-- On each prescribed finite interval the stopped auxiliary trajectory
extends to the full interval for every continuous additive drive. -/
theorem gradient_record_exists (w : ℝ → Ph) (hw : Continuous w) (ht : 0≤T) :
    ∃ X,IsRecord b w (w 0) T X := by
  have sm : ContDiff ℝ ∞ b := smooth_gradient_drift c
  obtain ⟨A,ha⟩ := (isCompact_Icc (a:=0) («b»:=T)).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨B,hb⟩ := (isCompact_Icc (a:=0) («b»:=T)).exists_bound_of_continuousOn
    (sm.continuous.comp hw).continuousOn
  have pa := (norm_nonneg _).trans (ha 0 ⟨le_rfl,ht⟩)
  have pb := (norm_nonneg _).trans (hb 0 ⟨le_rfl,ht⟩)
  let R := (B+1)*T+A+1
  have pr : 0<R := by unfold R; positivity
  let χ : ContDiffBump (0 : Ph) := ⟨R,R+1,pr,lt_add_one _⟩
  let f := fun x => χ x • b x
  have sf : ContDiff ℝ ∞ f := χ.contDiff.smul sm
  have cf : HasCompactSupport f := χ.hasCompactSupport.smul_right
  obtain ⟨X,hx⟩ := boundedRecord (sf.of_le (by simp))
    (sf.continuous.bounded_above_of_compact_support cf) hw (w 0) ht
  have init : X 0=w 0 := by simpa using hx.2 0 ⟨le_rfl,ht⟩
  have eq (s : ℝ) (hs : s ∈ W T) : f (X s)=b (X s) := by
    have k := gradient_cut_bound hg he c hc hh X w (fun t => χ (X t))
      (fun _ => ⟨χ.nonneg,χ.le_one⟩) pb hb init
      (fun _ hu => gradient_record_deriv sf.continuous hx hu) hs
    have l : ‖X s‖≤R := by
      have d := norm_add_le (X s-w s) (w s)
      rw [sub_add_cancel] at d
      unfold R
      linarith only [d,k,ha s hs,mul_le_mul_of_nonneg_left hs.2 (add_nonneg pb zero_le_one)]
    have z := χ.one_of_mem_closedBall (x:=X s) (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact l)
    simp [f,z]
  refine ⟨X,hx.1,fun t htime => ?_⟩
  rw [hx.2 t htime]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le htime.1]
  exact fun _ hs => eq _ ⟨hs.1,hs.2.trans htime.2⟩

end
end SlabHeat3D
