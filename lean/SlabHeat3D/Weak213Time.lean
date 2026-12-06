import SlabHeat3D.Weak213Maps
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate

variable {B : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "μ" => volume.restrict (Ioc (0:ℝ) B)

/-- The continuous representative and L² velocity on the paper interval. -/
structure Time213 (B : ℝ) (x d : ℝ → E) : Prop where
  cont : ContinuousOn x (Icc 0 B)
  vel : MemLp d 2 (volume.restrict (Ioc 0 B))
  diff : ∀ u v,0≤u → u≤v → v≤B → (∫ r in u..v,d r)=x v-x u

variable {x d : ℝ → E}

omit [CompleteSpace E] [CompleteSpace F] in
theorem map_mem213 (T : E →L[ℝ] F) (h : MemLp d 2 μ) : MemLp (T ∘ d) 2 μ :=
  ((T.comp_memLp (h.toLp d)).ae_eq (h.coeFn_toLp.mono fun _ e => congrArg T e))

theorem map_time213 (T : E →L[ℝ] F) (h : Time213 B x d) : Time213 B (T ∘ x) (T ∘ d) := by
  refine ⟨T.continuous.comp_continuousOn h.cont,map_mem213 T h.vel,?_⟩
  intro u v hu huv hv
  have i : IntervalIntegrable d volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((h.vel.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc hu hv) le_rfl))
  simp only [Function.comp_apply,T.intervalIntegral_comp_comm i,h.diff u v hu huv hv,map_sub]

/-- Fubini on the primitive of the velocity. The diagonal is null. -/
theorem triangle213 (hb : 0≤B) {f : ℝ → ℝ → ℂ}
    (i : Integrable (Function.uncurry f) (Measure.prod μ μ)) :
    (∫ r in (0:ℝ)..B,∫ t in (0:ℝ)..r,f r t)=
      ∫ t in (0:ℝ)..B,∫ r in t..B,f r t := by
  let g := fun r t => if t<r then f r t else 0
  have j : Integrable (Function.uncurry g) (Measure.prod μ μ) :=
    i.indicator (measurableSet_lt measurable_snd measurable_fst)
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
  refine Eq.trans ?_ ((integral_integral_swap (f:=g) j).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change (∫ t in (0:ℝ)..r,f r t)=∫ t in Ioc 0 B,(Iio r).indicator (f r) t
    rw [intervalIntegral.integral_of_le hr.1.le,integral_indicator measurableSet_Iio,
      Measure.restrict_congr_set Iio_ae_eq_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,
      inf_eq_right.mpr hr.2]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (∫ r in Ioc 0 B,(Ioi t).indicator (fun r => f r t) r)=∫ r in t..B,f r t
    rw [intervalIntegral.integral_of_le ht.2,setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi,max_eq_right ht.1.le]

end
end SlabHeat3D.EulerSum
