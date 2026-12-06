import SlabHeat3D.Pos208Graph
import SlabHeat3D.Pos208Outer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ}
variable {k : FreeWaves}

/-- Integrate the inner five coordinates of the graph over a fixed
box and retain Haar measure in the three outer coordinates. -/
theorem graph_lower208 (C : RegularCollisionChart ν k) (e : C.E=axes208)
    {f : FreeWaves → ℝ} {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (h : ∀ z ∈ Metric.ball (0:CollisionBase) r,d≤collisionGraphTest C f (0,z)) :
    ∃ (U : Set SlabWave) (L : ℝ≥0∞),IsOpen U ∧ k.1∈U ∧ 0<L ∧
      ∀ g : SlabWave → ℝ,Continuous g → (∀ x,g x∈Set.Icc 0 1) → Function.support g ⊆ U →
      L*(∫⁻ x,ENNReal.ofReal (g x) ∂waveLaw)≤
        ∫⁻ z : CollisionBase,ENNReal.ofReal (collisionGraphTest C (fun w => f w*g w.1) (0,z)) := by
  obtain ⟨U,o,u,t⟩ := outer_ball208 k.1 hr
  let A := (Metric.ball (0:ℝ×ℝ) r).indicator (fun _ => ENNReal.ofReal d)
  let D := (Metric.ball (0:RealTriple) r).indicator (fun _ => (1:ℝ≥0∞))
  have ma : Measurable A := measurable_const.indicator measurableSet_ball
  have md : Measurable D := measurable_const.indicator measurableSet_ball
  have pa : 0<∫⁻ x,A x := by
    unfold A
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd).ne'
      (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hr⟩).ne'
  have pd : 0<∫⁻ x,D x := by
    unfold D
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const,one_mul]
    exact Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hr⟩
  refine ⟨U,(∫⁻ x,A x)*(∫⁻ x,D x),o,u,ENNReal.mul_pos pa.ne' pd.ne',fun g c _ s => ?_⟩
  let G := fun x => ENNReal.ofReal (g x)
  have mg : Measurable G := c.measurable.ennreal_ofReal
  let B := (Metric.ball (0:RealTriple) r).indicator (fun z => G (k.1+torusAngles z))
  have mb : Measurable B := (mg.comp (show Continuous (fun z => k.1+torusAngles z) by
    unfold torusAngles; fun_prop).measurable).indicator measurableSet_ball
  have v : (∫⁻ x,G x ∂waveLaw)≤∫⁻ x,B x := t G mg (fun x hx => s (show g x≠0 by
    intro z; exact hx (by simp [G,z])))
  have m : Measurable (fun z : RealTriple × RealTriple => B z.1*D z.2) := (mb.comp measurable_fst).mul (md.comp measurable_snd)
  rw [mul_right_comm, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (zero_le _)) (zero_le _)) ?_
  rw [← lintegral_prod_mul mb.aemeasurable md.aemeasurable,
    ← lintegral_prod_mul ma.aemeasurable m.aemeasurable]
  apply lintegral_mono
  intro z
  change A z.1*(B z.2.1*D z.2.2)≤_
  by_cases a : z.1∈Metric.ball 0 r
  · by_cases b : z.2.1∈Metric.ball 0 r
    · by_cases l : z.2.2∈Metric.ball 0 r
      · have hz : z∈Metric.ball (0:CollisionBase) r := by
          simpa only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] using And.intro a (And.intro b l)
        simp only [A,B,D,G,Set.indicator_of_mem a,Set.indicator_of_mem b,
          Set.indicator_of_mem l,mul_one,graph_outer208 C e,ENNReal.ofReal_mul (hd.le.trans (h z hz))]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h z hz)) (zero_le _)
      · simp [D,l]
    · simp [B,b]
  · simp [A,a]

end
end SlabHeat3D.EulerSum
