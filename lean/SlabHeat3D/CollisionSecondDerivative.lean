import SlabHeat3D.WeakRegularLegs
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


abbrev WaveOffsets := RealTriple × RealTriple × RealTriple

/-- Local angular coordinates on the three independent waves. -/
def collisionChart (ν : ℝ) (k : FreeWaves) (z : WaveOffsets) :=
  collisionPhase ν (k.1+torusAngles z.1,k.2.1+torusAngles z.2.1,k.2.2+torusAngles z.2.2)

def legChart (ν : ℝ) (a : SlabWave) (z : RealTriple) :=
  bareFrequency ν (0,a+torusAngles z)

theorem leg_chart_smooth {ν : ℝ} (p : 0<ν) (a : SlabWave) :
    ContDiff ℝ ⊤ (legChart ν a) := by
  obtain ⟨R,_,e⟩ := angle_representative
  rw [show legChart ν a=(fun z => Dispersion.wave (ν^2) (R a+z)) by
    funext z
    rw [←dispersion_angle,legChart,show torusAngles (R a+z)=torusAngles (R a)+torusAngles z
      by simp [torusAngles],e]]
  exact (angular_wave_analytic (sq_pos_of_pos p)).comp (contDiff_const.add contDiff_id)

def offsetA : WaveOffsets →L[ℝ] RealTriple := ContinuousLinearMap.fst ℝ _ _
def offsetB : WaveOffsets →L[ℝ] RealTriple :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def offsetC : WaveOffsets →L[ℝ] RealTriple :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def offsetD := offsetA+offsetB-offsetC

theorem collision_chart_eq (ν : ℝ) (k : FreeWaves) :
    collisionChart ν k=legChart ν k.1 ∘ offsetA + legChart ν k.2.1 ∘ offsetB -
      legChart ν k.2.2 ∘ offsetC - legChart ν (k.1+k.2.1-k.2.2) ∘ offsetD := by
  funext z
  rw [collisionChart,phase_four]
  have e : (k.1+torusAngles z.1)+(k.2.1+torusAngles z.2.1)-(k.2.2+torusAngles z.2.2)=
      k.1+k.2.1-k.2.2+torusAngles (offsetD z) := by
    change _=k.1+k.2.1-k.2.2+torusAngles (z.1+z.2.1-z.2.2)
    rw [show torusAngles (z.1+z.2.1-z.2.2)=torusAngles z.1+torusAngles z.2.1-torusAngles z.2.2
      by simp [torusAngles]]
    abel
  dsimp only
  rw [e]
  rfl

theorem collision_chart_smooth {ν : ℝ} (p : 0<ν) (k : FreeWaves) :
    ContDiff ℝ ⊤ (collisionChart ν k) := by
  rw [collision_chart_eq]
  apply ContDiff.sub
  · apply ContDiff.sub
    · apply ContDiff.add <;> exact (leg_chart_smooth p _).comp_continuousLinearMap
    · exact (leg_chart_smooth p _).comp_continuousLinearMap
  · exact (leg_chart_smooth p _).comp_continuousLinearMap

/-- Pull both directions through the linear momentum constraint. -/
theorem leg_chart_second {ν : ℝ} (p : 0<ν) (a : SlabWave)
    (A : WaveOffsets →L[ℝ] RealTriple) (u v : WaveOffsets) :
    fderiv ℝ (fderiv ℝ (legChart ν a ∘ A)) 0 u v=
      fderiv ℝ (fderiv ℝ (legChart ν a)) 0 (A u) (A v) := by
  have c := leg_chart_smooth p a
  let B := (ContinuousLinearMap.compL ℝ WaveOffsets RealTriple ℝ).flip A
  have e : fderiv ℝ (legChart ν a ∘ A)=B ∘ (fderiv ℝ (legChart ν a) ∘ A) := by
    funext x
    exact (((c.differentiable (by simp) _).hasFDerivAt).comp x A.hasFDerivAt).fderiv
  have d : ContDiff ℝ ⊤ (fderiv ℝ (legChart ν a)) := c.fderiv_right le_top
  rw [e,(B.hasFDerivAt.comp 0 (((d.differentiable (by simp) _).hasFDerivAt).comp 0
    A.hasFDerivAt)).fderiv]
  change fderiv ℝ (fderiv ℝ (legChart ν a)) (A 0) (A u) (A v)=_
  rw [map_zero]

end
end SlabHeat3D
