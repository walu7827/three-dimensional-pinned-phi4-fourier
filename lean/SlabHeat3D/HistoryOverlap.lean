import SlabHeat3D.FaceHistory
import SlabHeat3D.RayOverlap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 (45) with arbitrary wave arguments, including the prescribed
zero extension on either grazing set. -/
theorem history_overlap {ν X ℓ t : ℝ} (p : 0<ν) (hx : X ∈ Set.Icc (0:ℝ) 1)
    (hl : 0≤ℓ) (ht : 0<t) (v w : SlabWave) :
    (∫ l,faceRead ν ℓ X v true (portPhase (l/t))*faceRead ν ℓ X w false (portPhase (l/t))
      ∂recordFrequency 1)=
    (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,faceRead ν ℓ X v true (fun u => hitBy u (t-r))*
      faceRead ν ℓ X w false (fun u => hitBy u r)) := by
  rcases v with ⟨a,y,z⟩
  rcases w with ⟨b,Y,Z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨h,_,f⟩ := AddCircle.eq_coe_Ico b
  subst a b
  simp_rw [face_read_ray]
  by_cases u : Real.sin k=0
  · simp [u]
  by_cases v : Real.sin h=0
  · simp [v]
  simp only [if_neg u,if_neg v]
  exact ray_overlap (limit_mass_positive p y z) u (limit_mass_positive p Y Z) v hx hl ht

theorem step_slots {ℓ : ℝ} (hl : 0<ℓ) (ν X r : ℝ) (w : SlabWave) :
    zeroCollisionStep ν ℓ (ℓ*X) r (reflectNormal w)=
      faceRead ν ℓ X w true (fun d => hitBy d r) ∧
    zeroCollisionStep ν ℓ (ℓ*X) r w=
      faceRead ν ℓ X w false (fun d => hitBy d r) := by
  simp only [zeroCollisionStep,mul_div_cancel_left₀ _ hl.ne',face_read_reverse,and_self]

end
end SlabHeat3D
