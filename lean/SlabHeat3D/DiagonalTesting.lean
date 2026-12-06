import SlabHeat3D.TimeTraceBound
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {B V : ℝ} {F : ℝ → E →L[ℝ] ℂ}
    (hb : 0≤B) (c : Continuous (fun p : E × ℝ => F p.2 p.1))
    (cost : ∀ z, (∫ t in (0:ℝ)..B, ‖F t z‖^2) ≤ ‖z‖^2/V)
local notation "m" => Measure.restrict (volume : Measure ℝ) (Ioc 0 B)
include hb c cost

omit [CompleteSpace E] in
theorem tested_rows {Z : ℝ → E} (hz : MemLp Z 2 m) :
    Integrable (fun t => ∫ r, ‖F t (Z r)‖^2 ∂m) m ∧
    (∫ t, ∫ r, ‖F t (Z r)‖^2 ∂m ∂m) ≤ ∫ r, ‖Z r‖^2/V ∂m := by
  let k := fun r t => ‖F t (Z r)‖^2
  have a : AEStronglyMeasurable (Function.uncurry k) (Measure.prod m m) := by
    have x := hz.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=m))
    have y : AEStronglyMeasurable (Prod.snd : ℝ × ℝ → ℝ) (Measure.prod m m) :=
      measurable_snd.aestronglyMeasurable
    have xy := x.prodMk y
    have v := (c.norm.pow 2).comp_aestronglyMeasurable xy
    exact v
  have i (r) : Integrable (k r) m :=
    ((((c.comp (continuous_const (y:=Z r) |>.prodMk continuous_id)).norm.pow 2).intervalIntegrable
      (μ:=volume) 0 B)).1
  have j : Integrable (fun r => ‖Z r‖^2/V) m :=
    ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz).div_const V
  have b (r) : (∫ t, k r t ∂m)≤‖Z r‖^2/V := by
    simpa only [intervalIntegral.integral_of_le hb] using cost (Z r)
  have l : Integrable (fun r => ∫ t, k r t ∂m) m := by
    apply j.mono' a.integral_prod_right'
    filter_upwards with r
    change ‖∫ t, k r t ∂m‖≤_
    have v : 0≤∫ t, k r t ∂m := integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg v]
    exact b r
  have e : Integrable (Function.uncurry k) (Measure.prod m m) := by
    refine (integrable_prod_iff a).mpr ⟨ae_of_all _ i,?_⟩
    simpa only [Function.uncurry,k,Real.norm_of_nonneg (sq_nonneg _)] using l
  exact ⟨e.integral_prod_right,(integral_integral_swap (f:=k) e).symm.trans_le (integral_mono l j b)⟩

/-- Use the absolutely continuous representative with square integrable
velocity. No time differentiation of the evolving source is required. -/
theorem diagonal_square {Z D : ℝ → E} (z : ContinuousOn Z (Icc 0 B)) (d : MemLp D 2 m)
    (h : ∀ u v, 0≤u → u≤v → v≤B → (∫ r in u..v, D r)=Z v-Z u) :
    ‖∫ t in (0:ℝ)..B, F t (Z t)‖^2 ≤
      2*(∫ r in (0:ℝ)..B, ‖Z r‖^2/V)+2*B^2*(∫ r in (0:ℝ)..B, ‖D r‖^2/V) := by
  have a : ContinuousOn (fun t => F t (Z t)) (Icc 0 B) :=
    c.comp_continuousOn (z.prodMk continuousOn_id)
  obtain ⟨i,b⟩ := tested_rows hb c cost (segment_l2 hb z)
  obtain ⟨j,e⟩ := tested_rows hb c cost d
  have p (t : ℝ) : MemLp (fun r => F t (D r)) 2 m := by
    apply ((F t).comp_memLp (d.toLp D)).ae_eq
    exact d.coeFn_toLp.mono fun _ hr => congrArg (F t) hr
  have q (t u v : ℝ) (hu : 0≤u) (huv : u≤v) (hv : v≤B) :
      (∫ r in u..v, F t (D r))=F t (Z v)-F t (Z u) := by
    have x : IntervalIntegrable D volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        ((d.integrable (by norm_num)).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hu hv) le_rfl))
    rw [(F t).intervalIntegral_comp_comm x,h u v hu huv hv,map_sub]
  refine (interval_square_bound hb a).trans ?_
  simp_rw [intervalIntegral.integral_of_le hb]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left e (by positivity : 0≤2*B^2)))
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (i.const_mul _) (j.const_mul _)]
  apply integral_mono_ae (((a.norm.pow 2).intervalIntegrable_of_Icc hb).1.const_mul _)
    ((i.const_mul _).add (j.const_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have l := time_point_bound hb ((F t).continuous.comp_continuousOn z) (p t) (q t)
    (Ioc_subset_Icc_self ht)
  simp only [intervalIntegral.integral_of_le hb] at l
  exact l


end
end SlabHeat3D
