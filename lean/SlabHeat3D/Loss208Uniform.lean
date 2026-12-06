import SlabHeat3D.Loss208Damped
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "μ₀" => volume.restrict (Ioi (0:ℝ))

include p in
/-- The original time majorant in (206) removes the width uniformly
in the outer momentum, before any identification with a density. -/
theorem uniform208 :
    ∃ e : ℝ → ℝ,Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ u,0<u → ∀ k,
      ‖damp208 ν u k-(loss208 ν k:ℂ)‖≤e u := by
  obtain ⟨b,i,h⟩ := majorant208 p
  let d := fun u t : ℝ => Real.exp (-u*t)
  have a (u t : ℝ) (hu : 0<u) (ht : 0<t) : d u t≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) ht.le)
  have j (u : ℝ) (hu : 0<u) : Integrable (fun t => d u t*b t) μ₀ := by
    refine i.norm.mono' ((show Continuous (d u) by unfold d; fun_prop).aestronglyMeasurable.mul
      i.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  have v : Tendsto (fun u => ∫ t,d u t*b t ∂μ₀) (𝓝[>] 0) (𝓝 (∫ t,b t ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖b t‖) ?_ ?_ i.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (j u hu).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
    · filter_upwards with t
      have c : Continuous (fun u => d u t*b t) := by unfold d; fun_prop
      simpa [d] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine ⟨fun u => 3*((∫ t,b t ∂μ₀)-(∫ t,d u t*b t ∂μ₀)),?_,fun u hu k => ?_⟩
  · simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=∫ t,b t ∂μ₀)).sub v).const_mul (3:ℝ)
  let F := fun t => oscillation208 ν t k
  have c : Continuous F := (oscillation_cont208 p).curry_left
  have m : Integrable F μ₀ := i.mono' c.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (h t ht k).2)
  have n : Integrable (fun t => (d u t:ℂ)*F t) μ₀ := by
    refine m.norm.mono' (show Continuous (fun t => (d u t:ℂ)*F t) by unfold d; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  dsimp only
  rw [loss208,loss_time208 p,damp208,←mul_sub,norm_mul,show ‖(3:ℂ)‖=(3:ℝ) by norm_num,
    ←integral_sub n m,←integral_sub (f:=b) (g:=fun t => d u t*b t) i (j u hu)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine norm_integral_le_of_norm_le (i.sub (j u hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖(d u t:ℂ)*F t-F t‖≤b t-d u t*b t
  rw [norm_sub_rev,show F t-(d u t:ℂ)*F t=((1-d u t:ℝ):ℂ)*F t by push_cast; ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (a u t hu ht)),show b t-d u t*b t=(1-d u t)*b t by ring]
  exact mul_le_mul_of_nonneg_left (h t ht k).2 (sub_nonneg.mpr (a u t hu ht))

end
end SlabHeat3D.EulerSum
