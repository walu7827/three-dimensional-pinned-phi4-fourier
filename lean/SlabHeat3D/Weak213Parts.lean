import SlabHeat3D.Weak213Unit
import SlabHeat3D.Weak213Energy
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {k : ℕ}
local notation "X" => ComplexSlots J (k+2)
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "W" => generatorMap213 (k:=k) (M:=M) p a s
variable (hn : 0<n)
local notation "P" => unitRead (M:=M) p zero_le_one a hn B
local notation "F" => clockFunctional (M:=M) p zero_le_one a hn B
local notation "N" => (n:ℝ)

/-- Extend the corrected (212), divided by n, to H¹ coefficients.
Apply the fixed identity to the velocity and integrate over t < r. -/
theorem parts213 (hb : 0≤B) {x d : ℝ → X} (h : Time213 B x d) :
    slabRead ν 1 ε B (fun r => W (x r)) =
      (∫ r in (0:ℝ)..B,P r (Z (d r)))-(P B (Z (x B))-P 0 (Z (x 0))) := by
  have w := map_time213 W h
  have z := map_time213 Z h
  have i : IntervalIntegrable (W ∘ d) volume 0 B := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (w.vel.integrable (by norm_num))
  have j : IntervalIntegrable (Z ∘ d) volume 0 B := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (z.vel.integrable (by norm_num))
  have c : ContinuousOn (fun r => F r (W (x r))) (Icc 0 B) := by
    have t := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp_continuousOn
      (w.cont.prodMk (continuousOn_id : ContinuousOn id (Icc 0 B)))
    exact t
  have c₀ : Continuous (fun r => F r (W (x 0))) := by
    have b : Continuous (fun r : ℝ => (W (x 0),r)) := continuous_const.prodMk continuous_id
    have t := (clock_functional_cont (M:=M) p zero_le_one a hn B).comp b
    exact t
  have e : (∫ r in (0:ℝ)..B,F r (W (x r)))-(∫ r in (0:ℝ)..B,F r (W (x 0))) =
      (∫ r in (0:ℝ)..B,P r (Z (d r)))-(P B (Z (x B))-P B (Z (x 0))) := by
    rw [←intervalIntegral.integral_sub (c.intervalIntegrable_of_Icc hb) (c₀.intervalIntegrable ..)]
    refine Eq.trans ?_ ((triangle213 hb (f:=fun r t => F r (W (d t)))
      (clock_prod213 (B:=B) (M:=M) (d:=W ∘ d) p a hn w.vel)).trans ?_)
    · apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hb] at hr
      have m : IntervalIntegrable (W ∘ d) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
          (i.1.mono_set (Ioc_subset_Ioc le_rfl hr.2))
      change _=(∫ t in (0:ℝ)..r,F r ((W ∘ d) t))
      rw [(F r).intervalIntegral_comp_comm m,w.diff 0 r le_rfl hr.1 hr.2,map_sub]
      rfl
    · have u : IntervalIntegrable (fun r => P r (Z (d r))) volume 0 B := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        ((unit_mem213 (B:=B) (M:=M) (d:=Z ∘ d) p a hn z.vel).integrable (by norm_num))
      have v : IntervalIntegrable (fun r => P B ((Z ∘ d) r)) volume 0 B := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        ((map_mem213 (P B) z.vel).integrable (by norm_num))
      have t : (∫ r in (0:ℝ)..B,P B ((Z ∘ d) r))=P B (Z (x B))-P B (Z (x 0)) := by
        rw [(P B).intervalIntegral_comp_comm j,z.diff 0 B le_rfl hb le_rfl,map_sub]
        rfl
      rw [←t,←intervalIntegral.integral_sub (f:=fun r => P r (Z (d r)))
        (g:=fun r => P B ((Z ∘ d) r)) u v]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hb] at hr
      exact end_interval213 p a s hn hr.2 (d r)
  rw [end_interval213 p a s hn hb] at e
  unfold slabRead
  simp_rw [←clock_functional_eq p zero_le_one a hn]
  linear_combination e

include hn in
theorem generator_cost213 (hb : 0<B) {x d : ℝ → X} (h : Time213 B x d) :
    ‖slabRead ν 1 ε B (fun r => W (x r))‖^2 ≤
      3*(B*timeEnergy n M B (Z ∘ d)+
        2*((2*timeEnergy n M B (Z ∘ x)+2*B^2*timeEnergy n M B (Z ∘ d))/B))/(N+1) := by
  have z := map_time213 Z h
  have m := unit_mem213 p a hn z.vel
  have v := (memLp_two_iff_integrable_sq_norm z.vel.aestronglyMeasurable).mp z.vel
  have r : (∫ t in (0:ℝ)..B,‖P t (Z (d t))‖^2)≤timeEnergy n M B (Z ∘ d)/(N+1) := by
    rw [timeEnergy,←intervalIntegral.integral_div,←intervalIntegral.integral_div]
    simp_rw [intervalIntegral.integral_of_le hb.le]
    exact integral_mono ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
      ((v.div_const V).div_const _) (fun t => unit_read_power p zero_le_one a hn B t (Z (d t)))
  have u := (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm
    (f:=fun t => P t (Z (d t))) hb.le) 2).trans
    ((interval_norm_square hb.le m).trans (mul_le_mul_of_nonneg_left r hb.le))
  have e (t : ℝ) (ht : t ∈ Icc 0 B) := (unit_read_power p zero_le_one a hn B t (Z (x t))).trans
    (div_le_div_of_nonneg_right (trace213 hb z ht) (by positivity))
  rw [parts213 p a s hn hb.le h]
  refine (three_term_square _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add u (e B ⟨hb.le,le_rfl⟩)) (e 0 ⟨le_rfl,hb.le⟩))
    (by norm_num : (0:ℝ)≤3)).trans_eq ?_)
  ring

end
end SlabHeat3D.EulerSum
