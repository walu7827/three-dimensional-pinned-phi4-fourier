import SlabHeat3D.CollisionEigenDirections
import SlabHeat3D.CollisionParameterSpace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


structure CollisionFrame (ν : ℝ) (k : FreeWaves) where
  coord : MorsePoint ≃L[ℝ] WaveOffsets
  weight : MorseVariable
  nonzero : ∀ i,weight i≠0
  diagonal : ∀ y i,fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0
    (coord (0,y)) (coord (0,morseAxis i))=y i*weight i

theorem collision_frame {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (r : (dispersionHessian ν (collisionWaves k 3)).det≠0) :
    Nonempty (CollisionFrame ν k) := by
  obtain ⟨v,d,n,h⟩ := collision_eigen_directions p k r
  have e (y : MorseVariable) (i) :
      fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0 (morseSpan v y) (v i)=y i*d i := by
    change fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0 (∑ j,y j • v j) (v i)=_
    simp [map_sum,ContinuousLinearMap.sum_apply,h,mul_ite]
  have inj : Function.Injective (morseSpan v) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    funext i
    have t := e y i
    rw [hy,map_zero,ContinuousLinearMap.zero_apply] at t
    exact (mul_eq_zero.mp t.symm).resolve_right (n i)
  obtain ⟨E,a⟩ := complete_morse_coordinates _ inj
  exact ⟨⟨E,d,n,fun y i => by rw [a,a,morse_span_axis,e]⟩⟩

end
end SlabHeat3D
