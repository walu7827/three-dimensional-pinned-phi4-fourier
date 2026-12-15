import SlabHeat3D.SlabGridEnergy
import SlabHeat3D.TransverseSlabModes

/-! # M3, Lemma le:fibre: the two-leg grid representation

Paper (proof of Lemma le:fibre): "Transverse translation invariance forces
total momentum `(p₁,0,0)`. With the unit Fourier basis … set
`f_p(k)=√(NM²) a_p(k)` … which gives the norm identity."

A quadratic coefficient `A x y` on the periodic grid is transformed in both
legs. The transform satisfies Parseval with the volume squared, and
transverse translation invariance confines it to total transverse momentum
zero.
-/

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate

variable {n : ℕ} {M : ℕ} [NeZero M]

/-- The two-leg grid transform `Â(k,q)=∑_{x,y} χ_k(x)χ_q(y)A(x,y)`. -/
def gridTransform2 (A : Site n M → Site n M → ℂ) (k q : SlabGrid n M) :=
  gridTransform (fun y => gridTransform (fun x => A x y) k) q

/-- **Two-leg Parseval**. -/
theorem grid_transform2_energy (A : Site n M → Site n M → ℂ) :
    ∑ k,∑ q,‖gridTransform2 A k q‖^2=slabVolume n M^2*∑ x,∑ y,‖A x y‖^2 := by
  have h1 (k : SlabGrid n M) : ∑ q,‖gridTransform2 A k q‖^2=
      slabVolume n M*∑ y,‖gridTransform (fun x => A x y) k‖^2 :=
    slab_grid_energy (fun y => gridTransform (fun x => A x y) k)
  simp_rw [h1]
  rw [← mul_sum,Finset.sum_comm]
  have h2 (y : Site n M) : ∑ k,‖gridTransform (fun x => A x y) k‖^2=
      slabVolume n M*∑ x,‖A x y‖^2 := slab_grid_energy (fun x => A x y)
  simp_rw [h2]
  rw [← mul_sum,Finset.sum_comm (f:=fun y x => ‖A x y‖^2)]
  ring

theorem face_character_symm (k x : Face M) : faceCharacter k x=faceCharacter x k := by
  unfold faceCharacter; congr 2; ring

theorem slab_char_face (k : SlabGrid n M) (a : Face M) :
    slabChar k ((0,a) : Site n M)=faceCharacter k.2 a := by
  simp [slabChar]

/-- **Transverse invariance forces zero total transverse momentum.** -/
theorem grid_transform2_momentum {A : Site n M → Site n M → ℂ}
    (inv : ∀ (a : Face M) x y,A (x+(0,a)) (y+(0,a))=A x y) {k q : SlabGrid n M}
    (hkq : k.2+q.2 ≠ 0) : gridTransform2 A k q=0 := by
  have shift (a : Face M) :
      gridTransform2 A k q=faceCharacter (k.2+q.2) (-a)*gridTransform2 A k q := by
    have e1 : gridTransform2 (fun x y => A (x+(0,a)) (y+(0,a))) k q=
        slabChar q (-(0,a))*slabChar k (-(0,a))*gridTransform2 A k q := by
      unfold gridTransform2
      rw [grid_transform_shift (fun y => gridTransform (fun x => A (x+(0,a)) y) k) q (0,a)]
      rw [mul_assoc]; congr 1
      have : (fun y => gridTransform (fun x => A (x+(0,a)) y) k)=
          fun y => slabChar k (-(0,a))*gridTransform (fun x => A x y) k := by
        funext y; exact grid_transform_shift (fun x => A x y) k (0,a)
      rw [this]
      unfold gridTransform; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
    have e0 : (fun x y => A (x+(0,a)) (y+(0,a)))=A := by funext x y; exact inv a x y
    rw [e0] at e1
    have : -((0,a) : Site n M)=(0,-a) := by ext <;> simp
    rw [this,slab_char_face,slab_char_face] at e1
    have c : faceCharacter (k.2+q.2) (-a)=faceCharacter q.2 (-a)*faceCharacter k.2 (-a) := by
      rw [face_character_symm,face_character_add,face_character_symm (-a),
        face_character_symm (-a)]; ring
    rw [c]; exact e1
  have sum0 : (∑ a : Face M,faceCharacter (k.2+q.2) (-a))=0 := by
    rw [← Equiv.sum_comp (Equiv.neg (Face M))]
    simp only [Equiv.neg_apply,neg_neg]
    simp_rw [face_character_symm (k.2+q.2)]
    rw [face_character_orthogonality,if_neg hkq]
  have tot : (M:ℂ)^2*gridTransform2 A k q=0 := by
    have : ∑ _a : Face M,gridTransform2 A k q=
        ∑ a : Face M,faceCharacter (k.2+q.2) (-a)*gridTransform2 A k q :=
      sum_congr rfl fun a _ => shift a
    rw [← sum_mul,sum0,zero_mul,sum_const,card_univ] at this
    simpa [Fintype.card_prod,ZMod.card,nsmul_eq_mul,sq] using this
  have hM : (M:ℂ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  exact (mul_eq_zero.1 tot).resolve_left hM

end
end SlabHeat3D
