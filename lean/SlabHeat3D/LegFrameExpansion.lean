import SlabHeat3D.FrameQuadraticExpansion
import SlabHeat3D.WaveQuadraticIncrement
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Dispersion

theorem leg_frame_expansion {ν : ℝ} (p : 0<ν) (k : SlabWave)
    (A : WaveOffsets →L[ℝ] RealTriple) {b : MorsePoint → WaveOffsets}
    (c : ContDiffAt ℝ ⊤ b 0) (o : b 0=0) (v : Fin 3 → WaveOffsets) :
    FrameExpansion (legChart ν k ∘ A) b v := by
  obtain ⟨R,_,e⟩ := angle_representative
  let m := ν^2
  have t : 0<m := sq_pos_of_pos p
  let z := fun x => R k+A (b x)
  let h := fun x => A (frameStep v x)
  have f : legChart ν k=(fun y => wave m (R k+y)) := by
    funext y
    rw [legChart,←dispersion_angle,show torusAngles (R k+y)=k+torusAngles y by
      rw [show torusAngles (R k+y)=torusAngles (R k)+torusAngles y by simp [torusAngles],e]]
  have j : ContDiffAt ℝ ⊤ z 0 :=
    contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 c)
  have u : ContDiffAt ℝ ⊤ h 0 := A.contDiff.contDiffAt.comp 0
    (show ContDiffAt ℝ ⊤ (frameStep v) 0 by unfold frameStep; fun_prop)
  have l : h 0=0 := by simp [h,frameStep]
  obtain ⟨d,s⟩ := wave_quadratic_smooth t j u l
  let Q := fun i j x => waveQuadratic m (z x) (h x) (A (v i)) (A (v j))
  refine ⟨(leg_chart_smooth p k).comp_continuousLinearMap,Q,fun i j => s _ _,
    fun i j x => wave_quadratic_symm ..,fun i j => ?_,?_⟩
  · unfold Q
    rw [l,wave_quadratic_center t,leg_chart_second p,f,
      show fderiv ℝ (fun y => wave m (R k+y))=(fun y => fderiv ℝ (wave m) (R k+y))
        from funext (fun _ => fderiv_comp_add_left _),fderiv_comp_add_left]
    simp [z,o,m]
  · have w : waveTangentDen m (z 0) (h 0)≠0 := by
      rw [l]
      exact (wave_tangent_den_pos t _).ne'
    filter_upwards [d.continuousAt.eventually_ne w] with x hx
    have D := (((leg_chart_smooth p k).differentiable (by simp) _).hasFDerivAt.comp
      (b x) A.hasFDerivAt).fderiv
    rw [D,ContinuousLinearMap.comp_apply,Function.comp_apply,Function.comp_apply,f,
      fderiv_comp_add_left,map_add]
    dsimp only
    rw [←add_assoc]
    refine (wave_quadratic_exact t (z x) (h x) hx).trans ?_
    have g : h x=∑ i,x.2 i • A (v i) := by simp [h,frameStep,map_sum]
    exact (congrArg₂ (waveQuadratic m (z x) (h x)) g g).trans
      (wave_quadratic_sum m (z x) (h x) (fun i => A (v i)) x.2)

end
end SlabHeat3D
