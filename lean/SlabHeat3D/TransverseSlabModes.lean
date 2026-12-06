import SlabHeat3D.TransverseWeakComplex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
namespace SlabHeat3D
open Matrix Complex Finset
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- Forward Fourier character on the physical periodic face (counting measure). -/
def faceCharacter (k x : Face M) : ℂ := ZMod.stdAddChar (-(k.1*x.1+k.2*x.2))

theorem face_character_add (k x y : Face M) :
    faceCharacter k (x+y)=faceCharacter k x*faceCharacter k y := by
  unfold faceCharacter
  rw [←AddChar.map_add_eq_mul]; congr 1; change -(k.1*(x.1+y.1)+k.2*(x.2+y.2))=_; ring

def faceFourier (k : Face M) (q : Field n M) (l : Fin (n+1)) := complexLayerPair (faceCharacter k) q l
def transverseSymbol (k : Face M) : ℂ :=
  (2-faceCharacter k (1,0)-faceCharacter k (-(1,0)))+
    (2-faceCharacter k (0,1)-faceCharacter k (-(0,1)))

private def moveFace (h : Face M) : Face M ≃ Face M where
  toFun x := x+h
  invFun x := x-h
  left_inv x := by simp
  right_inv x := by simp

private theorem bond_mode (k h : Face M) (q : Face M → ℝ) :
    (∑ x,(faceCharacter k (x+h)-faceCharacter k x)*((q (x+h)-q x : ℝ):ℂ))=
      (2-faceCharacter k h-faceCharacter k (-h))*(∑ x,faceCharacter k x*(q x:ℂ)) := by
  let w := faceCharacter k
  have diag := (moveFace h).sum_comp (fun x => w x*(q x:ℂ))
  change (∑ x,w (x+h)*(q (x+h):ℂ))=∑ x,w x*(q x:ℂ) at diag
  have A : (∑ x,w (x+h)*(q x:ℂ))=w h*∑ x,w x*(q x:ℂ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    change faceCharacter k (x+h)*_=_
    rw [face_character_add]; dsimp only [w]; ring
  have B : (∑ x,w x*(q (x+h):ℂ))=w (-h)*∑ x,w x*(q x:ℂ) := by
    have e := (moveFace h).sum_comp (fun x => w (x+(-h))*(q x:ℂ))
    change (∑ x,w ((x+h)+(-h))*(q (x+h):ℂ))=∑ x,w (x+(-h))*(q x:ℂ) at e
    simp only [add_neg_cancel_right] at e
    rw [e,Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    change faceCharacter k (x+(-h))*_=_
    rw [face_character_add]; dsimp only [w]; ring
  change (∑ x,(w (x+h)-w x)*((q (x+h)-q x : ℝ):ℂ))=_
  simp only [Complex.ofReal_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [diag,A,B]; dsimp only [w]; ring

theorem layered_fourier_stiffness (ν g ε : ℝ) (v : Fin (n+1) → ℝ)
    (k : Face M) (q : Field n M) (l : Fin (n+1)) :
    faceFourier k (hartreeMatrix ν g ε (fun i : I => v i.1) *ᵥ q) l=
      ((ν^2+3*ε*v l:ℝ):ℂ)*faceFourier k q l+
        (g:ℂ)*(freeNormal (faceFourier k q) l+transverseSymbol k*faceFourier k q l) := by
  unfold faceFourier
  rw [complex_layer_stiffness]
  have y (x : Face M) : shiftY x=x+(1,0) := by ext <;> simp [shiftY]
  have z (x : Face M) : shiftZ x=x+(0,1) := by ext <;> simp [shiftZ]
  simp_rw [y,z]
  rw [bond_mode k (1,0) (fun x => q (l,x)),bond_mode k (0,1) (fun x => q (l,x))]
  unfold transverseSymbol complexLayerPair; ring

theorem physical_transverse_stiffness {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (k : Face M) (q : Field n M) (l : Fin (n+1)) :
    let v := hartreeProfile n M hν hg hε hs
    faceFourier k (physicalHartree n M hν hg hε hs *ᵥ q) l=
      ((ν^2+3*ε*v (l,0):ℝ):ℂ)*faceFourier k q l+
        (g:ℂ)*(freeNormal (faceFourier k q) l+transverseSymbol k*faceFourier k q l) := by
  intro v
  have eq : v=fun i : I => v (i.1,0) := funext (fun i => physical_hartree_constant_on_layer hν hg hε hs i.1 i.2 0)
  change faceFourier k (hartreeMatrix ν g ε v *ᵥ q) l=_
  conv_lhs => rw [eq]
  exact layered_fourier_stiffness ν g ε (fun j => v (j,0)) k q l

end
end SlabHeat3D
