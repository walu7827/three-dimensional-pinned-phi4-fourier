import SlabHeat3D.WindowPairing
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem interval_norm_square {B : ℝ} (hb : 0≤B) {f : ℝ → ℂ} (c : MemLp f 2 (volume.restrict (Ioc 0 B))) :
    (∫ t in (0:ℝ)..B, ‖f t‖)^2 ≤ B*(∫ t in (0:ℝ)..B, ‖f t‖^2) := by
  have m : MemLp (fun t => ‖f t‖) 2 (volume.restrict (Ioc 0 B)) := c.norm
  have a := real_pair_square (memLp_const (1:ℝ)) m
  simp only [one_mul,one_pow,←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at a
  exact a

theorem segment_l2 {E : Type*} [NormedAddCommGroup E] {B : ℝ} (hb : 0≤B)
    {f : ℝ → E} (c : ContinuousOn f (Icc 0 B)) :
    MemLp f 2 (volume.restrict (Ioc 0 B)) :=
  (memLp_two_iff_integrable_sq_norm (c.intervalIntegrable_of_Icc (μ:=volume) hb).1.aestronglyMeasurable).mpr
    ((c.norm.pow 2).intervalIntegrable_of_Icc hb).1

theorem interval_square_bound {B : ℝ} (hb : 0≤B) {f : ℝ → ℂ} (c : ContinuousOn f (Icc 0 B)) :
    ‖∫ t in (0:ℝ)..B, f t‖^2 ≤ B*(∫ t in (0:ℝ)..B, ‖f t‖^2) := by
  have m := segment_l2 hb c
  have a := interval_norm_square hb m
  exact (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hb) 2).trans a

theorem time_difference_bound {B : ℝ} {f d : ℝ → ℂ} (hb : 0≤B) (c : MemLp d 2 (volume.restrict (Ioc 0 B)))
    (h : ∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, d r)=f v-f u) {s t : ℝ} (hs : s∈Icc 0 B) (ht : t∈Icc 0 B) :
    ‖f t-f s‖ ≤ ∫ r in (0:ℝ)..B, ‖d r‖ := by
  have a (u v : ℝ) (hu : 0≤u) (hv : v≤B) (e : u≤v) :
      ‖f v-f u‖ ≤ ∫ r in (0:ℝ)..B, ‖d r‖ := by
    rw [←h u v hu e hv]
    exact (intervalIntegral.norm_integral_le_integral_norm e).trans
      (intervalIntegral.integral_mono_interval hu e hv
        (ae_of_all _ fun _ => norm_nonneg _) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
          (c.norm.integrable (by norm_num))))
  rcases le_total s t with e|e
  · exact a s t hs.1 ht.2 e
  · rw [norm_sub_rev]
    exact a t s ht.1 hs.2 e

theorem time_point_bound {B : ℝ} (hb : 0≤B) {f d : ℝ → ℂ} (cf : ContinuousOn f (Icc 0 B))
    (cd : MemLp d 2 (volume.restrict (Ioc 0 B)))
    (h : ∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, d r)=f v-f u) {t : ℝ} (ht : t∈Icc 0 B) :
    B*‖f t‖^2 ≤ 2*(∫ r in (0:ℝ)..B, ‖f r‖^2)+
      2*B^2*(∫ r in (0:ℝ)..B, ‖d r‖^2) := by
  let J := ∫ r in (0:ℝ)..B, ‖d r‖
  have a : J^2 ≤ B*(∫ r in (0:ℝ)..B, ‖d r‖^2) := interval_norm_square hb cd
  have i : IntervalIntegrable (fun r => 2*‖f r‖^2) volume 0 B :=
    ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_const.mul (cf.norm.pow 2))
  have k : (∫ _ in (0:ℝ)..B, ‖f t‖^2) ≤ ∫ r in (0:ℝ)..B, (2*‖f r‖^2+2*J^2) := by
    apply intervalIntegral.integral_mono_on hb intervalIntegrable_const (i.add intervalIntegrable_const)
    intro r hr
    have b : ‖f t‖ ≤ ‖f r‖+J := by
      have u := time_difference_bound hb cd h hr ht
      have v := norm_add_le (f t-f r) (f r)
      rw [sub_add_cancel] at v
      exact v.trans ((add_le_add_left u _).trans_eq (add_comm ..))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) b 2,sq_nonneg (‖f r‖-J)]
  rw [intervalIntegral.integral_add i intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,smul_eq_mul,
    sub_zero] at k
  nlinarith [mul_le_mul_of_nonneg_left a hb]


end
end SlabHeat3D
