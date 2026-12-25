import SlabHeat3D.M6Readout
import SlabHeat3D.M6KineticAnalytic

/-! # M6, R27 (259): `G_ℓ^{kin}(α)=\min\mathcal D_α=G_ℓ(α)` for every `α>0`

At the exit face `b` of `k` the incoming condition of `ϑk` gives `t_b-E_b=(1+R)(t_b-h^c)/2`,
so the outgoing trace reading is `2t_bw(t_b-E_b)` at the exit face. Summing `k` and `ϑk`
gives `∑_bt_b∫w(t_b-E_b)=\min\mathcal D_α` for `α>‖A‖`. Both sides are analytic on
`(0,∞)`, so they agree for all `α>0`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal InnerProductSpace
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
variable {ν ℓ α : ℝ} (p : 0<ν)

/-- The outgoing trace integrand `e_k(t_k-h^c(\text{exit}_k))`. -/
def exitTrace (p : 0<ν) (ℓ α : ℝ) (w : SlabWave) : ℝ :=
  exitFactorR ν w*(impactSignR (exitSide w)/2-statSol p ℓ α (exitPoint w))

/-- The left and right face terms of `\min\mathcal D_α`. -/
def leftTerm (E : GraphState ν) (k : SlabWave) : ℝ := slabWeight ν k*(1/2)*(1/2-E.left k)
def rightTerm (E : GraphState ν) (k : SlabWave) : ℝ := slabWeight ν k*(-1/2)*(-1/2-E.right k)

theorem reflect_law : MeasurePreserving reflectNormal waveLaw waveLaw := axis_wave_law none

theorem exit_side_neg {w : SlabWave} (h : Real.sin (normalAngle w.1)<0) : exitSide w=false := by
  simp [exitSide, firstWall, waveSign, not_lt.mpr h.le]

theorem exit_side_pos {w : SlabWave} (h : 0<Real.sin (normalAngle w.1)) : exitSide w=true := by
  simp [exitSide, firstWall, waveSign, h]

section Readout
variable (hl : 0<ℓ) (hα : ‖jointCollision p‖<α)
include hl hα

theorem exit_trace_pairs : ∀ᵐ w ∂waveLaw,
    (Real.sin (normalAngle w.1)<0 → exitTrace p ℓ α w=2*leftTerm (evenState p hl hα) w ∧
      exitTrace p ℓ α (reflectNormal w)=2*rightTerm (evenState p hl hα) w) ∧
    (0<Real.sin (normalAngle w.1) → exitTrace p ℓ α w=2*rightTerm (evenState p hl hα) w ∧
      exitTrace p ℓ α (reflectNormal w)=2*leftTerm (evenState p hl hα) w) := by
  have hα0 : 0<α := (norm_nonneg _).trans_lt hα
  filter_upwards [stat_admissible_ae p hl hα, trace_right_even p hl hα] with w ⟨h1, h2⟩ tR
  have R0 := (exit_reflection_mem p w).1
  have R1 : (1+exitReflection ν w)≠0 := by linarith
  have sr := (reflect_angle_trig w).1
  have i1 := stat_incoming p hl hα0 h1
  have i2 := stat_incoming p hl hα0 h2
  rw [reflect_twice, reflection_reflect] at i2
  have eL : (evenState p hl hα).left w=1/2*(statSol p ℓ α (0,w)+statSol p ℓ α (0,reflectNormal w)) := rfl
  simp only [leftTerm, rightTerm, eL, tR, evenOf, thetaPt, exitTrace, exitFactorR, slabWeight,
    speed_reflect, reflection_reflect]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have s' : 0<Real.sin (normalAngle (reflectNormal w).1) := by rw [sr]; linarith
    rw [wall_neg_sin hs] at i1
    rw [wall_pos_sin s'] at i2
    simp only [wallPos, impactSignR, if_true, Bool.false_eq_true, if_false] at i1 i2
    simp only [exitPoint, exit_side_neg hs, exit_side_pos s', impactSignR, if_true,
      Bool.false_eq_true, if_false]
    constructor
    · rw [i2]; field_simp; ring
    · rw [i1]; field_simp; ring
  · have s' : Real.sin (normalAngle (reflectNormal w).1)<0 := by rw [sr]; linarith
    rw [wall_pos_sin hs] at i1
    rw [wall_neg_sin s'] at i2
    simp only [wallPos, impactSignR, if_true, Bool.false_eq_true, if_false] at i1 i2
    simp only [exitPoint, exit_side_pos hs, exit_side_neg s', impactSignR, if_true,
      Bool.false_eq_true, if_false]
    constructor
    · rw [i2]; field_simp; ring
    · rw [i1]; field_simp; ring

theorem face_terms_integrable :
    Integrable (leftTerm (evenState p hl hα)) waveLaw ∧ Integrable (rightTerm (evenState p hl hα)) waveLaw := by
  have wm := slab_weight_measurable ν
  have wb := slab_weight_abs p (ν:=ν)
  have EL := (evenState p hl hα).toPrimitiveState.left_traceL2 p
  have ER := (evenState p hl hα).toPrimitiveState.right_traceL2 p
  exact ⟨traceL2_mul (traceL2_const p (1/2)) (traceL2_sub (traceL2_const p (1/2)) EL) wm wb,
    traceL2_mul (traceL2_const p (-1/2)) (traceL2_sub (traceL2_const p (-1/2)) ER) wm wb⟩

theorem exit_trace_meas : Measurable (exitTrace p ℓ α) :=
  exit_factor_r_meas.mul ((((measurable_of_finite impactSignR).comp exit_side_meas).div_const 2).sub
    ((stat_sol_meas p).comp exit_point_meas))

/-- **The outgoing trace reading is `\min\mathcal D_α`.** -/
theorem exit_trace_primal :
    (∫ w, exitTrace p ℓ α w ∂waveLaw)=
      ∫ k, (leftTerm (evenState p hl hα) k+rightTerm (evenState p hl hα) k) ∂waveLaw := by
  obtain ⟨iL, iR⟩ := face_terms_integrable p hl hα
  have pr := exit_trace_pairs p hl hα
  set L := leftTerm (evenState p hl hα)
  set R := rightTerm (evenState p hl hα)
  have gm := exit_trace_meas p hl hα
  have gi : Integrable (exitTrace p ℓ α) waveLaw := by
    refine ((iL.norm.add iR.norm).const_mul 2).mono' gm.aestronglyMeasurable ?_
    filter_upwards [pr, exit_wave_regular] with w ⟨a, b⟩ hs
    rcases lt_or_gt_of_ne hs with h|h
    · rw [(a h).1, norm_mul, Real.norm_two, Pi.add_apply]; nlinarith [norm_nonneg (R w), norm_nonneg (L w)]
    · rw [(b h).1, norm_mul, Real.norm_two, Pi.add_apply]; nlinarith [norm_nonneg (R w), norm_nonneg (L w)]
  have gi2 : Integrable (fun w => exitTrace p ℓ α (reflectNormal w)) waveLaw :=
    reflect_law.integrable_comp_of_integrable gi
  have hm2 : AEStronglyMeasurable (exitTrace p ℓ α) (Measure.map reflectNormal waveLaw) := by
    rw [reflect_law.map_eq]; exact gm.aestronglyMeasurable
  have e := integral_map reflect_law.measurable.aemeasurable hm2
  rw [reflect_law.map_eq] at e
  have sum : ∀ᵐ w ∂waveLaw, exitTrace p ℓ α w+exitTrace p ℓ α (reflectNormal w)=2*(L w+R w) := by
    filter_upwards [pr, exit_wave_regular] with w ⟨a, b⟩ hs
    rcases lt_or_gt_of_ne hs with h|h
    · rw [(a h).1, (a h).2]; ring
    · rw [(b h).1, (b h).2]; ring
  have t := integral_add gi gi2
  rw [integral_congr_ae sum, ← e, integral_const_mul] at t
  linarith

/-- **`G_ℓ^{kin}(α)=\min\mathcal D_α`** for `α>‖A‖`. -/
theorem kinetic_primal_large : kineticWidth p ℓ α=primalWidth p ℓ ((norm_nonneg _).trans_lt hα) := by
  rw [kinetic_exit p hl hα, stat_primal_value p hl hα]
  exact exit_trace_primal p hl hα

end Readout
section Physical
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ)

include a scale hd aspect hl in
/-- **R27 (259):** for every `α>0`, `G_ℓ^{kin}(α)=\min\mathcal D_α=G_ℓ(α)`. -/
theorem m6_r27_259 (hα : 0<α) : kineticWidth p ℓ α=primalWidth p ℓ hα := by
  obtain ⟨hb, hJm⟩ := crossing_bath_bounds p a scale hd aspect hl
  have hJb : ∀ T, 0<T → |(crossingBath p ℓ T).re| ≤ 1/2 := fun T hT => by
    have := hb T hT; rw [abs_of_nonneg this.1]; exact this.2
  have eq := analytic_continuation_pos (f:=kineticWidth p ℓ) (g:=primalValue p ℓ)
    (fun β hβ => kinetic_width_analytic p hJm hJb hβ)
    (fun β hβ => primal_value_analytic p ℓ hl hβ) (norm_nonneg (jointCollision p))
    (fun β hβ => by
      rw [kinetic_primal_large p hl hβ, primal_width_value p hl])
  rw [eq α hα, primal_width_value p hl]

end Physical

end
end SlabHeat3D
