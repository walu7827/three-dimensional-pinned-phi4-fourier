import SlabHeat3D.ResonanceMarginals
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem atomless_angle : NoAtoms waveHaar := by
  haveI : Nontrivial WaveCircle :=
    ⟨⟨(π:WaveCircle),0,fun e => Real.pi_ne_zero
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (show π ∈ Ico (0:ℝ) (2*π) from
        ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩)).mp e)⟩⟩
  unfold waveHaar
  infer_instance

private theorem isolated_angle {f : ℝ → ℝ} (a : ∀ x,AnalyticAt ℝ f x) (b : f 0≠0) :
    Set.Countable {x | f x=0} := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro x hx
  have t : ∀ᶠ y in 𝓝[≠] x,f y≠0 := by
    by_contra h
    have v : AnalyticOnNhd ℝ f Set.univ := fun z _ => a z
    have e : f=(fun _ => 0) :=
      v.eq_of_frequently_eq (fun _ _ => analyticAt_const) (z₀:=x) h
    exact b (congrFun e 0)
  obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp t)
  refine ⟨U,o,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨m,hx⟩)⟩
  rintro y ⟨hy,hz⟩
  exact show y=x from by_contra fun n => hU hy n hz

private theorem circle_nonzero {f : WaveCircle → ℝ}
    (a : ∀ x,AnalyticAt ℝ (fun t : ℝ => f t) x) (b : f 0≠0) :
    ∀ᵐ k ∂waveHaar,f k≠0 := by
  letI := atomless_angle
  have t := isolated_angle a (by simpa using b)
  rw [ae_iff]
  apply measure_mono_null _ ((t.image (fun x : ℝ => (x:WaveCircle))).measure_zero waveHaar)
  intro k h
  obtain ⟨x,_,e⟩ := AddCircle.eq_coe_Ico k
  exact ⟨x,by simpa [e] using h,e⟩

def torusAngles (z : RealTriple) : SlabWave := (z.1,z.2.1,z.2.2)

/-- The analytic zero-set step of R6. Successive sections through zero
supply a nonzero value for almost every next one-dimensional slice. -/
theorem analytic_wave_nonzero {f : SlabWave → ℝ} (m : Measurable f)
    (c : ContDiff ℝ ⊤ (fun z => f (torusAngles z))) (b : f 0≠0) :
    ∀ᵐ k ∂waveLaw,f k≠0 := by
  have t : ∀ᵐ x ∂waveHaar,f (x,0,0)≠0 := by
    apply circle_nonzero _ b
    intro x
    have v := c.comp (show ContDiff ℝ ⊤ (fun y : ℝ => (y,(0:ℝ),(0:ℝ))) by fun_prop)
    simpa [Function.comp_def,torusAngles] using (v.contDiffAt (x:=x)).analyticAt
  rw [waveLaw]
  apply (Measure.ae_prod_iff_ae_ae (p:=fun k : SlabWave => f k≠0)
    (measurableSet_eq_fun m measurable_const).compl).mpr
  filter_upwards [t] with x hx
  obtain ⟨u,_,rfl⟩ := AddCircle.eq_coe_Ico x
  have s : ∀ᵐ y ∂waveHaar,f (u,y,0)≠0 := by
    apply circle_nonzero _ hx
    intro y
    have v := c.comp (show ContDiff ℝ ⊤ (fun w : ℝ => (u,w,(0:ℝ))) by fun_prop)
    simpa [Function.comp_def,torusAngles] using (v.contDiffAt (x:=y)).analyticAt
  have g : Measurable (fun z : WaveCircle × WaveCircle => f (u,z)) :=
    m.comp (measurable_const.prodMk measurable_id)
  apply (Measure.ae_prod_iff_ae_ae (p:=fun z : WaveCircle × WaveCircle => f (u,z)≠0)
    (measurableSet_eq_fun g measurable_const).compl).mpr
  filter_upwards [s] with y hy
  obtain ⟨v,_,rfl⟩ := AddCircle.eq_coe_Ico y
  apply circle_nonzero _ hy
  intro z
  exact ((c.comp (show ContDiff ℝ ⊤ (fun w : ℝ => (u,v,w)) by fun_prop)).contDiffAt
    (x:=z)).analyticAt

end
end SlabHeat3D
