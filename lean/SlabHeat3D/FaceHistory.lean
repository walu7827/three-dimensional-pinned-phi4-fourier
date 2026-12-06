import SlabHeat3D.RayHistoryRead
import SlabHeat3D.CollisionCoordinates
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem read_period (d X ℓ : ℝ) (s : Bool) (F : ℝ → ℂ) :
    Function.Periodic (fun k => rayRead d X ℓ k s F) (2*π) := by
  intro k
  simp only [rayRead,hitMass,impactTime,firstWall,normalTravel,
    wallReflectivity,bandFrequency,Real.sin_add_two_pi,Real.cos_add_two_pi]

/-- Test (45) on the wave torus, with zero on the grazing set. -/
def faceRead (ν ℓ X : ℝ) (w : SlabWave) (s : Bool) (F : ℝ → ℂ) :=
  if (fourier 1 w.1).im=0 then 0 else
    (read_period (limitingNormalMass ν w.2.1 w.2.2) X ℓ s F).lift w.1

theorem face_read_ray (ν ℓ X k : ℝ) (y z : WaveCircle) (s : Bool) (F : ℝ → ℂ) :
    faceRead ν ℓ X ((k:WaveCircle),y,z) s F=
      if Real.sin k=0 then 0 else rayRead (limitingNormalMass ν y z) X ℓ k s F := by
  have e := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at e
  simp only [faceRead,e,Complex.exp_ofReal_mul_I_im,Function.Periodic.lift_coe]

theorem face_read_phase (ν ℓ X l t : ℝ) (w : SlabWave) (s : Bool) :
    faceRead ν ℓ X w s (portPhase (l/t))=faceImpactSymbol ν ℓ l t (X,w) s := by
  rcases w with ⟨a,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  subst a
  rw [face_read_ray]
  split
  next h =>
    have e := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at e
    simp only [faceImpactSymbol,e,Complex.exp_ofReal_mul_I_im,h,if_true]
  next h => rw [ray_phase,face_impact_symbol_ray _ _ _ _ _ h]

theorem face_read_bound {ν : ℝ} (p : 0<ν) (ℓ X : ℝ) (w : SlabWave) (s : Bool)
    {F : ℝ → ℂ} (b : ∀ u,‖F u‖≤1) : ‖faceRead ν ℓ X w s F‖≤1/2 := by
  rcases w with ⟨a,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  subst a
  rw [face_read_ray]
  split
  · norm_num
  next h => exact ray_read_bound (limit_mass_positive p y z) h X ℓ s b

def reflectNormal (w : SlabWave) : SlabWave := (-w.1,w.2)

theorem face_read_reverse (ν ℓ X : ℝ) (w : SlabWave) (F : ℝ → ℂ) :
    faceRead ν ℓ X (reflectNormal w) false F=faceRead ν ℓ X w true F := by
  rcases w with ⟨a,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  subst a
  change faceRead ν ℓ X (-(k:WaveCircle),y,z) false F=_
  rw [←AddCircle.coe_neg,face_read_ray,face_read_ray]
  simp [rayRead,hitMass,impactTime,
    firstWall,waveSign,normalTravel,wallReflectivity,bandFrequency]

/-- Zero-collision step solution in physical position, read along the
backward characteristic. The trace includes an impact at time r. -/
def zeroCollisionStep (ν ℓ x r : ℝ) (w : SlabWave) :=
  faceRead ν ℓ (x/ℓ) w false (fun d => hitBy d r)

end
end SlabHeat3D
