import SlabHeat3D.NormalModeStiffness
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "L" => Fin (n+1)
local notation "S" => Site n M

def normalFriction (l : L) : ℂ := ((if l=0 then 1 else 0 : ℝ)+(if l=Fin.last n then 1 else 0):ℝ)

variable [NeZero M]

theorem face_projection_onto (k : Face M) : ∃ J : Matrix S L ℂ,faceProjection n k*J=1 := by
  let J : Matrix S L ℂ := fun j l => (Pi.single (l,(0:Face M)) 1 : S → ℂ) j
  refine ⟨J,?_⟩; ext l r
  change ((faceProjection n k) *ᵥ Pi.single (r,(0:Face M)) 1) l=_
  rw [mulVec_single_one]; change (if r=l then faceCharacter k 0 else 0)=(1:Matrix L L ℂ) l r
  simp [faceCharacter,Matrix.one_apply,eq_comm]

theorem face_projection_column {A : Matrix L L ℂ} (k : Face M) (l : L) (i : S) :
    (A*faceProjection n k) l i=A l i.1*faceCharacter k i.2 := by
  simp [Matrix.mul_apply,faceProjection,mul_ite]

theorem fourier_pencil_intertwines (ν g ε : ℝ) (v : L → ℝ) (k : Face M) (z : ℂ) :
    faceProjection n k*wavePencil (complexStiffness (hartreeMatrix ν g ε (fun i : S => v i.1))) faceFriction z=
      wavePencil (normalModeMatrix ν g ε v k) normalFriction z*faceProjection n k := by
  rw [wavePencil,wavePencil,Matrix.mul_add,Matrix.add_mul,fourier_stiffness_intertwines]
  congr 1; ext l j; rw [mul_diagonal,diagonal_mul]
  change (if j.1=l then faceCharacter k j.2 else 0)*(z*(z+normalFriction j.1))=
    (z*(z+normalFriction l))*(if j.1=l then faceCharacter k j.2 else 0)
  by_cases e : j.1=l <;> simp [e,mul_comm]

theorem surjective_projection_inverse {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {A : Matrix a a ℂ} {B : Matrix b b ℂ} {F : Matrix b a ℂ}
    (hi : IsUnit A) (h : F*A=B*F) (onto : ∃ J : Matrix a b ℂ,F*J=1) :
    IsUnit B ∧ F*A⁻¹=B⁻¹*F := by
  obtain ⟨J,hj⟩ := onto
  have ha := A.isUnit_iff_isUnit_det.mp hi
  have e : B*(F*A⁻¹)=F := by rw [←Matrix.mul_assoc,←h,Matrix.mul_assoc,mul_nonsing_inv A ha,Matrix.mul_one]
  have right : B*(F*A⁻¹*J)=1 := by rw [←Matrix.mul_assoc,e,hj]
  have hb : IsUnit B := isUnit_iff_exists_inv.mpr ⟨_,right⟩
  refine ⟨hb,?_⟩; conv_rhs => rw [←e]
  exact (Matrix.nonsing_inv_mul_cancel_left B _ (B.isUnit_iff_isUnit_det.mp hb)).symm

theorem layered_mode_green_matrices {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (v : L → ℝ) (hv : ∀ l,0≤v l) (k : Face M) {z : ℂ} (hz : 0<z.re) :
    let K := complexStiffness (hartreeMatrix ν g ε (fun i : S => v i.1))
    let N := normalModeMatrix ν g ε v k
    let W := wavePencil K faceFriction z
    let B := wavePencil N normalFriction z
    IsUnit N ∧ IsUnit B ∧ faceProjection n k*K⁻¹=N⁻¹*faceProjection n k ∧ faceProjection n k*W⁻¹=B⁻¹*faceProjection n k := by
  intro K N W B
  let A := hartreeMatrix ν g ε (fun i : S => v i.1)
  have ka : IsUnit K := (physical_hartree_posDef hν hg hε (fun (i : S) => hv i.1)).isUnit.map Complex.ofRealHom.mapMatrix
  have wa : IsUnit W := (native_laplace_resolvent hν hg hε (fun (i : S) => hv i.1) (native_green_path_solves _) hz).1
  obtain ⟨a,c⟩ := surjective_projection_inverse ka (fourier_stiffness_intertwines ν g ε v k) (face_projection_onto k)
  obtain ⟨b,d⟩ := surjective_projection_inverse wa (fourier_pencil_intertwines ν g ε v k z) (face_projection_onto k)
  exact ⟨a,b,c,d⟩

end
end SlabHeat3D
