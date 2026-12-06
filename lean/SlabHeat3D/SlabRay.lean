import SlabHeat3D.PhysicalForwardReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- In R13 §2 the sign true follows the ray, false traces it backwards.
Time a is w/ℓ in the scaled position X. -/
def rayCount (ν : ℝ) (s : Bool) (a : ℝ) (x : PacketPoint) :=
  endpointLeg (limitingNormalMass ν x.2.2.1 x.2.2.2) x.1 s (normalAngle x.2.1) a

def rayLegMap (ν : ℝ) (s : Bool) (a : ℝ) (j : ℕ) (x : PacketPoint) :=
  rayEndpoint (limitingNormalMass ν x.2.2.1 x.2.2.2) x.1 a s (normalAngle x.2.1) j
    x.2.2.1 x.2.2.2

def slabRay (ν : ℝ) (s : Bool) (a : ℝ) (x : PacketPoint) :=
  rayLegMap ν s a (rayCount ν s a x) x

def rayEnergy (ν : ℝ) (s : Bool) (a : ℝ) (x : PacketPoint) : ℝ :=
  wallReflectivity (limitingNormalMass ν x.2.2.1 x.2.2.2) (normalAngle x.2.1) ^
    rayCount ν s a x

theorem normal_angle_trig (k : ℝ) :
    Real.sin (normalAngle (k:WaveCircle))=Real.sin k ∧
    Real.cos (normalAngle (k:WaveCircle))=Real.cos k := by
  have t (r : ℝ) : fourier 1 (r:WaveCircle)=Complex.exp (r*Complex.I) := by
    simpa using normal_carrier (n:=1) (Fin.last 1) r
  have e := t (normalAngle (k:WaveCircle))
  rw [normal_angle_coe,t] at e
  exact ⟨by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e.symm,
    by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e.symm⟩

theorem ray_count_coe (ν : ℝ) (s : Bool) (a X k : ℝ) (y z : WaveCircle) :
    rayCount ν s a (X,(k:WaveCircle),y,z)=endpointLeg (limitingNormalMass ν y z) X s k a := by
  simp only [rayCount,endpointLeg,normalTravel,bandFrequency,firstWall,
    (normal_angle_trig k).1,(normal_angle_trig k).2]

theorem ray_leg_coe (ν : ℝ) (s : Bool) (a X k : ℝ) (y z : WaveCircle) (j : ℕ) :
    rayLegMap ν s a j (X,(k:WaveCircle),y,z)=
      rayEndpoint (limitingNormalMass ν y z) X a s k j y z := by
  have e : (((-1:ℝ)^j*normalAngle (k:WaveCircle):ℝ):WaveCircle)=
      (((-1:ℝ)^j*k:ℝ):WaveCircle) := by
    rcases neg_one_pow_eq_or ℝ j with t|t <;> simp [t,normal_angle_coe]
  simp only [rayLegMap,rayEndpoint,rayPosition,rayGap,normalTravel,bandFrequency,firstWall,
    (normal_angle_trig k).1,(normal_angle_trig k).2,e]

theorem ray_energy_coe (ν : ℝ) (s : Bool) (a X k : ℝ) (y z : WaveCircle) :
    rayEnergy ν s a (X,(k:WaveCircle),y,z)=
      wallReflectivity (limitingNormalMass ν y z) k ^ endpointLeg (limitingNormalMass ν y z) X s k a := by
  simp only [rayEnergy,ray_count_coe,wallReflectivity,bandFrequency,
    (normal_angle_trig k).1,(normal_angle_trig k).2]

theorem forward_ray_eq (ν : ℝ) (g : C(PacketPoint,ℂ)) (a : ℝ) (x : PacketPoint) :
    forwardRay ν g a x=(rayEnergy ν true a x:ℂ)*g (slabRay ν true a x) := rfl

end
end SlabHeat3D
