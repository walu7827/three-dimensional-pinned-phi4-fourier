import SlabHeat3D.LocalRecordLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
private theorem reflected_ray (d X ℓ k l q : ℝ) (s : Bool) :
    impactSymbol d X ℓ (-k) l q s=impactSymbol d X ℓ k l q (!s) := by
  have a : firstWall s (-k)=firstWall (!s) k := by cases s <;> simp [firstWall,waveSign]
  simp only [impactSymbol,impactTerm,impactFactor,impactTime,a,normalTravel,wallReflectivity,
    bandFrequency,Real.cos_neg,Real.sin_neg,abs_neg]

private theorem neg_arg (n : ℤ) (w : WaveCircle) : fourier n (-w)=conj (fourier n w) := by
  rw [fourier_apply,smul_neg]
  exact fourier_neg'

theorem reverse_frequency (ν : ℝ) (x : PacketPoint) :
    bareFrequency ν (reverseWave x)=bareFrequency ν x := by
  simp only [bareFrequency,limitingNormalMass,reverseWave,neg_arg,Complex.conj_re]

/-- Reversing the right wave switches the branch, including the
zero convention at grazing. The record phase is not conjugated. -/
theorem reverse_impact (ν ℓ l q : ℝ) (x : PacketPoint) (s : Bool) :
    faceImpactSymbol ν ℓ l q (reverseWave x) s=faceImpactSymbol ν ℓ l q x (!s) := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨r,e⟩ : ∃ r : ℝ,(r:WaveCircle)=w :=
    ⟨(AddCircle.equivIco (2*π) 0 w).val,(AddCircle.equivIco (2*π) 0).symm_apply_apply w⟩
  subst w
  by_cases h : Real.sin r=0
  · have a := normal_carrier (n:=1) (Fin.last 1) r
    simp only [Fin.val_last,Nat.cast_one,one_mul] at a
    simp only [reverseWave,faceImpactSymbol,neg_arg,a,Complex.conj_im,Complex.exp_ofReal_mul_I_im,h,neg_zero,if_true]
  · have b : Real.sin (-r)≠0 := by simpa using h
    change faceImpactSymbol ν ℓ l q (X,-(r:WaveCircle),-y,-z) s=_
    rw [←AddCircle.coe_neg,face_impact_symbol_ray _ _ _ _ _ b,
      face_impact_symbol_ray _ _ _ _ _ h,reflected_ray]
    simp only [limitingNormalMass,neg_arg,Complex.conj_re]

end
end SlabHeat3D
