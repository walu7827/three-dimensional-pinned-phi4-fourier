import SlabHeat3D.FaceHistory
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem wall_measurable (s : Bool) : Measurable (firstWall s) := by
  have m : Measurable (fun k : ℝ => waveSign s*Real.sin k) := by fun_prop
  have e : firstWall s=(fun k => if 0<waveSign s*Real.sin k then true else false) := by
    funext k
    simp [firstWall]
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const m) measurable_const measurable_const

private theorem atom_measurable {Z : Type} [MeasurableSpace Z] {d X k : Z → ℝ}
    (md : Measurable d) (mx : Measurable X) (mk : Measurable k)
    (ℓ : ℝ) (s : Bool) {F : Z → ℝ → ℂ} (m : Measurable (Function.uncurry F)) (i : ℕ) :
    Measurable (fun z => hitMass (d z) (k z) s i*F z (ℓ*impactTime (d z) (X z) s (k z) i)) := by
  have w := (wall_measurable s).comp mk
  have a : Measurable (fun z => impactSign (imageWall (firstWall s (k z)) i)) :=
    (measurable_of_finite (fun u => impactSign (imageWall u i))).comp w
  have b : Measurable (fun z => firstSpan (firstWall s (k z)) (X z)) :=
    Measurable.ite (measurableSet_eq_fun w measurable_const) (measurable_const.sub mx) mx
  have c : Measurable (fun z => wallReflectivity (d z) (k z)) := by
    unfold wallReflectivity bandFrequency
    fun_prop
  have v : Measurable (fun z => normalTravel (d z) (k z)) := by
    unfold normalTravel bandFrequency
    fun_prop
  have t := (measurable_const (a := ℓ)).mul ((b.add (measurable_const (a := (i:ℝ)))).div v)
  apply Measurable.mul _ (m.comp (measurable_id.prodMk t))
  unfold hitMass
  exact a.mul (by fun_prop)

/-- Joint measurability includes the clock variable. The step test
has jumps even away from grazing, so continuity would be too strong. -/
theorem face_read_measurable {Z : Type} [MeasurableSpace Z] {ν : ℝ} (p : 0<ν)
    (ℓ : ℝ) {X : Z → ℝ} {w : Z → SlabWave} (mx : Measurable X) (mw : Measurable w)
    (s : Bool) {F : Z → ℝ → ℂ} (m : Measurable (Function.uncurry F))
    (b : ∀ z u,‖F z u‖≤1) :
    Measurable (fun z => faceRead ν ℓ (X z) (w z) s (F z)) := by
  let k (z : Z) := (AddCircle.measurableEquivIco (2*π) 0 (w z).1).val
  have mk : Measurable k := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2*π) 0).measurable.comp mw.fst)
  have rep (z) : (k z:WaveCircle)=(w z).1 :=
    (AddCircle.equivIco (2*π) 0).symm_apply_apply _
  let d (z : Z) := limitingNormalMass ν (w z).2.1 (w z).2.2
  have md : Measurable d := by unfold d limitingNormalMass; fun_prop
  let g (i : ℕ) (z : Z) :=
    hitMass (d z) (k z) s i*F z (ℓ*impactTime (d z) (X z) s (k z) i)
  let f (n : ℕ) (z : Z) := if Real.sin (k z)=0 then (0:ℂ) else ∑ i ∈ Finset.range n,g i z
  have mf (n) : Measurable (f n) :=
    Measurable.ite (measurableSet_eq_fun (Real.measurable_sin.comp mk) measurable_const)
      measurable_const ((Finset.range n).measurable_sum fun i _ => atom_measurable md mx mk ℓ s m i)
  apply measurable_of_tendsto_metrizable mf
  apply tendsto_pi_nhds.mpr
  intro z
  have e := face_read_ray ν ℓ (X z) (k z) (w z).2.1 (w z).2.2 s (F z)
  rw [rep] at e
  rw [e]
  by_cases h : Real.sin (k z)=0
  · simp [f,h]
  simp only [f,if_neg h]
  exact (ray_read_summable (limit_mass_positive p _ _) h (X z) ℓ s (b z)).of_norm.hasSum.tendsto_sum_nat

end
end SlabHeat3D
