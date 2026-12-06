import SlabHeat3D.TransverseSlabModes
namespace SlabHeat3D
open Complex Finset AddChar
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem cyclic_sum (x : ZMod M) : (∑ k : ZMod M,ZMod.stdAddChar (-(k*x)))=if x=0 then (M:ℂ) else 0 := by
  by_cases h : x=0
  · simp [h,ZMod.card]
  · simp only [if_neg h]
    have e (k : ZMod M) : -(k*x)=(-x)*k := by ring
    simp_rw [e]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M (neg_ne_zero.mpr h))

theorem face_character_orthogonality (x : Face M) :
    (∑ k : Face M,faceCharacter k x)=if x=0 then (M:ℂ)^2 else 0 := by
  have e (k : Face M) : faceCharacter k x=ZMod.stdAddChar (-(k.1*x.1))*ZMod.stdAddChar (-(k.2*x.2)) := by
    rw [faceCharacter,neg_add,AddChar.map_add_eq_mul]
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,←Finset.sum_mul,cyclic_sum]
  rcases x with ⟨a,b⟩; by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,Prod.ext_iff,pow_two]

/-- Exact inversion at every face site, including period one. Neither
the cosine nor sine components have been discarded. -/
theorem physical_face_fourier_recovery (q : Field n M) (l : Fin (n+1)) (x : Face M) :
    (∑ k : Face M,faceCharacter k (-x)*faceFourier k q l)=(M:ℂ)^2*(q (l,x):ℂ) := by
  unfold faceFourier complexLayerPair
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (z : Face M) : (∑ k : Face M,faceCharacter k (-x)*(faceCharacter k z*(q (l,z):ℂ)))=
      (if z=x then (M:ℂ)^2 else 0)*(q (l,z):ℂ) := by
    simp_rw [←mul_assoc,←face_character_add,←Finset.sum_mul,face_character_orthogonality]
    simp only [show -x+z=z-x by abel,sub_eq_zero]
  simp_rw [e]; simp [ite_mul]

end
end SlabHeat3D
