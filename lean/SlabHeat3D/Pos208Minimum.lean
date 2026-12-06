import SlabHeat3D.Pos208Exchange
import SlabHeat3D.Pos208Compare
import SlabHeat3D.Pos208Order
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)

include p in
/-- R23 after (208). Each outer wave has a neighborhood with a
strictly positive lower bound on the continuous loss representative. -/
theorem local_loss208 (x : SlabWave) :
    ∃ (U : Set SlabWave) (L : ℝ≥0∞),IsOpen U ∧ x∈U ∧ 0<L ∧
      ∀ y∈U,L≤collisionAngularVolume*ENNReal.ofReal (loss208 ν y) := by
  obtain ⟨b,q,r⟩ := exchange208 p x
  obtain ⟨C,e⟩ := internal_chart208 p r
  obtain ⟨K,f,i,t,c,s,a,v,z⟩ := weighted_cut208 p C
  obtain ⟨R,d,hR,hd,h⟩ := graph_ball208 p C q i t c s z
  obtain ⟨U,L,o,u,l,m⟩ := graph_lower208 C e hR hd h
  refine ⟨U,L,o,u,l,tested_lower208 o ?_ ?_⟩
  · exact (ENNReal.continuous_const_mul collision_angular_volume_ne_top).comp
      (ENNReal.continuous_ofReal.comp (loss_cont208 p))
  · exact fun g cg j w => (m g cg j w).trans (graph_upper208 p C i t c s a v cg j)

include p in
/-- The attained strictly positive minimum λ_* used in (209).
This concerns the single-leg loss only. -/
theorem minimum_loss208 :
    ∃ x : SlabWave,0<loss208 ν x ∧ ∀ y,loss208 ν x≤loss208 ν y := by
  obtain ⟨x,_,m⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (loss_cont208 p).continuousOn
  refine ⟨x,?_,fun y => m (Set.mem_univ y)⟩
  obtain ⟨U,L,_,u,l,h⟩ := local_loss208 p x
  have a := l.trans_le (h x u)
  by_contra! t
  rw [ENNReal.ofReal_eq_zero.mpr t,mul_zero] at a
  exact lt_irrefl _ a

end
end SlabHeat3D.EulerSum
