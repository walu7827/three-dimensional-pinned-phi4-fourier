import SlabHeat3D.NativeLaplaceResolvent
import SlabHeat3D.TransverseSlabModes
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "L" => Fin (n+1)
local notation "S" => Site n M

def normalIncidence (n : ℕ) : Matrix (Fin n) (Fin (n+1)) ℂ :=
  fun r => Pi.single r.succ 1-Pi.single r.castSucc 1

theorem normal_incidence_action (q : L → ℂ) (r : Fin n) : (normalIncidence n *ᵥ q) r=q r.succ-q r.castSucc := by
  change (Pi.single r.succ (1:ℂ)-Pi.single r.castSucc 1) ⬝ᵥ q=_
  rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

theorem normal_laplacian_action (q : L → ℂ) (l : L) :
    (((normalIncidence n)ᵀ*normalIncidence n) *ᵥ q) l=freeNormal q l := by
  rw [←mulVec_mulVec]
  change (∑ r : Fin n,(normalIncidence n) r l*(normalIncidence n *ᵥ q) r)=_
  unfold freeNormal; apply Finset.sum_congr rfl; intro r _
  rw [normal_incidence_action]; by_cases h : r.succ=l <;> by_cases b : r.castSucc=l <;> simp [normalIncidence,h,b]

variable [NeZero M]
def normalModeMatrix (ν g ε : ℝ) (v : L → ℝ) (k : Face M) : Matrix L L ℂ :=
  diagonal (fun l => ((ν^2+3*ε*v l:ℝ):ℂ)+(g:ℂ)*transverseSymbol k)+
    (g:ℂ) • ((normalIncidence n)ᵀ*normalIncidence n)

theorem normal_mode_action (ν g ε : ℝ) (v : L → ℝ) (k : Face M) (q : L → ℂ) (l : L) :
    (normalModeMatrix ν g ε v k *ᵥ q) l=((ν^2+3*ε*v l:ℝ):ℂ)*q l+
      (g:ℂ)*(freeNormal q l+transverseSymbol k*q l) := by
  simp only [normalModeMatrix,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,normal_laplacian_action]; ring

def faceProjection (n : ℕ) (k : Face M) : Matrix (Fin (n+1)) (Site n M) ℂ :=
  fun l i => if i.1=l then faceCharacter k i.2 else 0

theorem face_projection_action (k : Face M) (q : S → ℂ) (l : L) :
    (faceProjection n k *ᵥ q) l=∑ a : Face M,faceCharacter k a*q (l,a) := by
  change (∑ i : S,(if i.1=l then faceCharacter k i.2 else 0)*q i)=_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; simp [ite_mul]

theorem face_projection_real (k : Face M) (q : Field n M) (l : L) :
    (faceProjection n k *ᵥ fun j => (q j:ℂ)) l=faceFourier k q l := face_projection_action k _ l

/-- Equality on full matrices, obtained by applying the real slab stencil
to every point source, with no division by transverse volume. -/
theorem fourier_stiffness_intertwines (ν g ε : ℝ) (v : L → ℝ) (k : Face M) :
    faceProjection n k*complexStiffness (hartreeMatrix ν g ε (fun i : S => v i.1))=
      normalModeMatrix ν g ε v k*faceProjection n k := by
  let A := hartreeMatrix ν g ε (fun i : S => v i.1)
  let F := faceProjection n k
  let N := normalModeMatrix ν g ε v k
  ext l j
  let e : Field n M := Pi.single j 1
  have proj (q : Field n M) : F *ᵥ (fun a => (q a:ℂ))=faceFourier k q := funext (face_projection_real k q)
  have s := layered_fourier_stiffness ν g ε v k e l
  have eq (a : S) : (e a:ℂ)=(Pi.single j (1:ℂ) : S → ℂ) a := by
    by_cases h : a=j <;> simp [e,Pi.single_apply,h]
  have b : F *ᵥ (fun a => (e a:ℂ))=F.col j := by simp_rw [eq]; exact mulVec_single_one F j
  have f : faceFourier k e=F.col j := (proj e).symm.trans b
  have a : A *ᵥ e=A.col j := mulVec_single_one A j
  change (F *ᵥ (fun i => (A i j:ℂ))) l=(N *ᵥ F.col j) l
  rw [normal_mode_action,←f]
  have eq' : (fun i => (A i j:ℂ))=(fun i => ((A *ᵥ e) i:ℂ)) := by rw [a]; rfl
  rw [eq',proj]; exact s

end
end SlabHeat3D
