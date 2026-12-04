import SlabHeat3D.HartreeFixedPoint
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

def transverseTranslate (k : Face M) : I ≃ I where
  toFun i := (i.1,i.2+k)
  invFun i := (i.1,i.2-k)
  left_inv i := by simp
  right_inv i := by simp

private def faceTranslate (k : Face M) : Face M ≃ Face M where
  toFun a := a+k
  invFun a := a-k
  left_inv a := by simp
  right_inv a := by simp

private def translatedBond (k : Face M) : SlabBond n M ≃ SlabBond n M :=
  ((Equiv.refl (Fin n)).prodCongr (faceTranslate k)).sumCongr
    ((transverseTranslate k).sumCongr (transverseTranslate k))

omit [NeZero M] in
private theorem ends_translate (k : Face M) (e : SlabBond n M) :
    slabBondEnds (translatedBond k e)=
      (transverseTranslate k (slabBondEnds e).1,transverseTranslate k (slabBondEnds e).2) := by
  rcases e with e|e
  · rfl
  · rcases e with e|e <;> rcases e with ⟨l,y,z⟩ <;> rcases k with ⟨a,b⟩ <;>
      simp [translatedBond,transverseTranslate,slabBondEnds,shiftY,shiftZ] <;> abel

omit [NeZero M] in
private theorem incidence_translate (k : Face M) (e : SlabBond n M) (i : I) :
    slabIncidence (translatedBond k e) (transverseTranslate k i)=slabIncidence e i := by
  classical
  simp [slabIncidence,ends_translate,Pi.single_apply]

theorem hartree_matrix_translate (ν g ε : ℝ) (v : Field n M) (k : Face M) :
    hartreeMatrix ν g ε (v ∘ transverseTranslate k)=
      (hartreeMatrix ν g ε v).submatrix (transverseTranslate k) (transverseTranslate k) := by
  classical
  ext i j
  have b := (translatedBond (n:=n) k).sum_comp (fun e => slabIncidence e (transverseTranslate k i)*slabIncidence e (transverseTranslate k j))
  simp only [incidence_translate] at b
  simp only [hartreeMatrix,Matrix.add_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,b]
  congr 1; by_cases h : i=j <;> simp [diagonal,h]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "v⋆" => hartreeProfile n M hν hg hε hs

theorem physical_hartree_transverse_translation (k : Face M) (i : I) :
    v⋆ (transverseTranslate k i)=v⋆ i := by
  obtain ⟨pos,fix,unique⟩ := physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs
  have H := unique (v⋆ ∘ transverseTranslate k) (fun j => (pos _).1.le) (fun j => by
    rw [hartree_matrix_translate,inv_submatrix_equiv]
    exact fix (transverseTranslate k j))
  exact congrFun H i

theorem physical_hartree_constant_on_layer (l : Fin (n+1)) (a b : Face M) :
    v⋆ (l,a)=v⋆ (l,b) := by
  simpa [transverseTranslate,add_comm] using physical_hartree_transverse_translation hν hg hε hs (a-b) (l,b)

end
end SlabHeat3D
