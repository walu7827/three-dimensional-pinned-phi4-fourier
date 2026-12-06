import SlabHeat3D.AxisResonance
import SlabHeat3D.AxisPull
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

private theorem reflected_form (p : 0<ν) (i : Option Bool) (g f : K) :
    regularCollisionForm ν p g (⇑f ∘ axisWave i)=
      ∫ k,g k*bareCollisionOperator ν p f (axisWave i k) ∂waveLaw := by
  have m := axis_wave_law i
  have e := (MeasurableEquiv.ofInvolutive _ (axis_wave_twice i) m.measurable).measurableEmbedding
  have t := axis_collision_form p i (⇑g ∘ axisWave i) f
  rw [show (⇑g ∘ axisWave i) ∘ axisWave i=⇑g from
    funext fun k => congrArg g (axis_wave_twice i k),
    ←bare_operator_form p ((Lp.memLp g).comp_measurePreserving m) (Lp.memLp f),Lp.toLp_coeFn] at t
  rw [t,←m.integral_comp e (fun k => g k*bareCollisionOperator ν p f (axisWave i k))]
  simp only [Function.comp_apply,axis_wave_twice i _]

theorem axis_wave_collision (p : 0<ν) (i : Option Bool) (f : K) :
    ⇑(bareCollisionOperator ν p (((Lp.memLp f).comp_measurePreserving (axis_wave_law i)).toLp _))
      =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p f) ∘ axisWave i := by
  have m := axis_wave_law i
  let u := (Lp.memLp f).comp_measurePreserving m
  let v := (Lp.memLp (bareCollisionOperator ν p f)).comp_measurePreserving m
  have e : star (bareCollisionOperator ν p (u.toLp _))=star (v.toLp _) := by
    apply ext_inner_right ℂ
    intro g
    have a := bare_operator_inner p (Lp.memLp g) u
    have b := bare_bilinear_test (Lp.memLp g) (v.toLp _)
    rw [Lp.toLp_coeFn] at a b
    rw [a,b,reflected_form p i g f]
    exact integral_congr_ae ((EventuallyEq.refl _ _).mul v.coeFn_toLp.symm)
  rw [star_injective e]
  exact v.coeFn_toLp

/-- The position reflection and the common wave reflection commute
with the actual slice operator. -/
theorem axis_joint_collision (p : 0<ν) (i : Option Bool) (f : H) :
    axisPull i (jointCollision p f)=jointCollision p (axisPull i f) := by
  have t := joint_collision_iff p (Lp.memLp (axisPull i f)) (axisPull i (jointCollision p f))
  have d := joint_collision_iff p (Lp.memLp f) (jointCollision p f)
  rw [Lp.toLp_coeFn] at t d
  apply t.mp
  have m := (axis_position_law i).quasiMeasurePreserving
  have n := (axis_wave_law i).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (axis_pull_ae i (jointCollision p f)),
    Measure.ae_ae_of_ae_prod (axis_pull_ae i f),m.ae (show ∀ᵐ X ∂cellLaw,∃ u : MemLp
      (fun k => f (X,k)) 2 waveLaw,(fun k => jointCollision p f (X,k)) =ᵐ[waveLaw]
      ⇑(bareCollisionOperator ν p (u.toLp _)) from d.mpr rfl)] with X a b c
  obtain ⟨u,g⟩ := c
  let v := u.toLp _
  let w := (Lp.memLp v).comp_measurePreserving (axis_wave_law i)
  have e : (fun k => axisPull i f (X,k)) =ᵐ[waveLaw] ⇑v ∘ axisWave i := by
    filter_upwards [b,n.ae u.coeFn_toLp] with k h r
    exact h.trans r.symm
  have l := w.ae_eq e.symm
  refine ⟨l,?_⟩
  rw [show l.toLp _=w.toLp _ from Lp.ext (l.coeFn_toLp.trans (e.trans w.coeFn_toLp.symm))]
  filter_upwards [a,n.ae g,axis_wave_collision p i v] with k h r q
  exact h.trans (r.trans q.symm)

end
end SlabHeat3D
