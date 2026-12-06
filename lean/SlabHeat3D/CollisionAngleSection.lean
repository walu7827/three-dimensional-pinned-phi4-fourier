import SlabHeat3D.CollisionMorseSplitting
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Recenter the three independent torus variables at k. -/
def shiftWaves (k : FreeWaves) (u : WaveOffsets) : FreeWaves :=
  (k.1+torusAngles u.1,k.2.1+torusAngles u.2.1,k.2.2+torusAngles u.2.2)

theorem shiftWaves_continuous (k : FreeWaves) : Continuous (shiftWaves k) := by
  unfold shiftWaves torusAngles
  fun_prop

theorem shifted_collision_derivative (ν : ℝ) (k : FreeWaves) (u : WaveOffsets) :
    fderiv ℝ (collisionChart ν (shiftWaves k u)) 0=fderiv ℝ (collisionChart ν k) u := by
  have e : collisionChart ν (shiftWaves k u)=fun v => collisionChart ν k (u+v) := by
    funext v
    simp [collisionChart,shiftWaves,torusAngles,add_assoc,Prod.mk_add_mk]
  rw [e,fderiv_comp_add_left,add_zero]

private structure SectionAt {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [Zero Y] (μ : Measure X) (ν : Measure Y)
    (k : X) (T : Y → X) where
  R : X → Y
  m : Measurable R
  z : R k=0
  inv : ∀ x,T (R x)=x
  cont : ∀ᶠ x in 𝓝 k,ContinuousAt R x
  dom : μ.map R ≤ ν

private def SectionAt.pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [Zero Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {k : X} {T : Y → X} (a : SectionAt μ ν k T)
    {U V : Type} [MeasurableSpace U] [MeasurableSpace V] [TopologicalSpace U] [TopologicalSpace V] [Zero V]
    {σ : Measure U} {τ : Measure V} [SFinite σ] [SFinite τ]
    {l : U} {P : V → U} (b : SectionAt σ τ l P) :
    SectionAt (μ.prod σ) (ν.prod τ) (k,l) (Prod.map T P) where
  R := Prod.map a.R b.R
  m := a.m.prodMap b.m
  z := Prod.ext a.z b.z
  inv x := Prod.ext (a.inv _) (b.inv _)
  cont := by
    filter_upwards [continuous_fst.continuousAt.eventually a.cont,
      continuous_snd.continuousAt.eventually b.cont] with x hx hy
    exact hx.prodMap hy
  dom := by
    rw [←Measure.map_prod_map μ σ a.m b.m]
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.prod_apply hs,Measure.prod_apply hs]
    exact lintegral_mono' a.dom (fun _ => b.dom _)

private def circleSection (k : WaveCircle) :
    SectionAt waveHaar volume k (fun t : ℝ => k+(t:WaveCircle)) := by
  let e := AddCircle.equivIoc (2*π) (-π)
  let r := fun w : WaveCircle => (e w).val
  have m : Measurable r := measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc (2*π) (-π)).measurable
  have z : r 0=0 := by
    have u : (0:ℝ) ∈ Set.Ioc (-π) (-π+2*π) := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    simpa [r,e] using congrArg Subtype.val (AddCircle.equivIoc_coe_eq u)
  have seam : (0:WaveCircle)≠((-π:ℝ):WaveCircle) := by
    intro h
    have v : r 0=π := by
      have u : π ∈ Set.Ioc (-π) (-π+2*π) := ⟨by linarith [Real.pi_pos],by linarith⟩
      have t : ((π:ℝ):WaveCircle)=((-π:ℝ):WaveCircle) := by
        refine (congrArg (fun t : ℝ => (t:WaveCircle)) (show π= -π+2*π by ring)).trans ?_
        dsimp
        rw [AddCircle.coe_period,add_zero]
      rw [h,←t]
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq u)
    exact Real.pi_ne_zero (v.symm.trans z)
  let d := fun w => w + -k
  have cd : Continuous d := continuous_id.add continuous_const
  refine ⟨r ∘ d,m.comp cd.measurable,by simpa [d] using z,?_,?_,?_⟩
  · intro w
    change k+(e.symm (e (d w)))=w
    rw [Equiv.symm_apply_apply]
    unfold d
    abel
  · filter_upwards [cd.continuousAt.eventually (eventually_ne_nhds (by simpa [d] using seam :
        d k≠((-π:ℝ):WaveCircle)))] with w hw
    exact (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIoc _ _ hw)).comp cd.continuousAt
  · have small : waveHaar≤volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      intro s
      rw [Measure.smul_apply,smul_eq_mul]
      exact le_mul_of_one_le_left' (by
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.two_le_pi]))
    apply (Measure.map_mono small (m.comp cd.measurable)).trans
    rw [←Measure.map_map m cd.measurable,(measurePreserving_add_right volume (-k)).map_eq]
    unfold r
    rw [←Function.comp_def,←Measure.map_map measurable_subtype_coe
      (AddCircle.measurePreserving_equivIoc (2*π) (a := -π)).measurable,
      (AddCircle.measurePreserving_equivIoc (2*π)).map_eq,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).map_comap]
    exact Measure.restrict_le_self

private def waveSection (k : SlabWave) :
    SectionAt waveLaw volume k (fun t => k+torusAngles t) :=
  (circleSection k.1).pair ((circleSection k.2.1).pair (circleSection k.2.2))

/-- The centered section is continuous near the center. Its pushforward
is dominated by angular volume since each normalized factor divides by 2π. -/
theorem collision_angle_section (k : FreeWaves) :
    ∃ R : FreeWaves → WaveOffsets,Measurable R ∧ R k=0 ∧
      (∀ w,shiftWaves k (R w)=w) ∧ (∀ᶠ w in 𝓝 k,ContinuousAt R w) ∧
      freeLaw.map R≤volume := by
  let a := (waveSection k.1).pair ((waveSection k.2.1).pair (waveSection k.2.2))
  exact ⟨a.R,a.m,a.z,a.inv,a.cont,a.dom⟩

end
end SlabHeat3D
