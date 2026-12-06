import SlabHeat3D.Variance44Gram
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M

local notation "Four" => ComplexSlots J 4

def pairArray44 (A : J × J → ℂ) : ComplexSlots J 2 := fun u => A (u 0,u 1)

theorem pairArray44_length (A : J × J → ℂ) : cLength (pairArray44 A)=cLength A := by
  unfold cLength cMass
  rw [←Equiv.sum_comp (finTwoArrowEquiv J).symm]
  rfl

/-- Collect the six labelled contractions before applying the crossing
Gram estimate to the remaining quadratic tensor. -/
def collected44 (D : J → J → ℂ) (T : Four) : ComplexSlots J 2 :=
  pairArray44 (fun z => sameTrace44 D false T z.1 z.2)+
  pairArray44 (crossTrace44 D false false T)+pairArray44 (crossTrace44 D false true T)+
  pairArray44 (crossTrace44 D true false T)+pairArray44 (crossTrace44 D true true T)+
  pairArray44 (fun z => sameTrace44 D true T z.1 z.2)

theorem collected44_bound (D : J → J → ℂ) (T : Four) :
    (Real.sqrt Vol)⁻¹*cLength (collected44 D T)≤sixTraces44 D T := by
  have w {X : Type} [Fintype X] (a b c d e f : X → ℂ) :
      cLength (a+b+c+d+e+f)≤cLength a+cLength b+cLength c+cLength d+cLength e+cLength f :=
    by
      apply (coeff_add _ _).trans
      refine add_le_add ?_ le_rfl
      apply (coeff_add _ _).trans
      refine add_le_add ?_ le_rfl
      apply (coeff_add _ _).trans
      refine add_le_add ?_ le_rfl
      exact (coeff_add _ _).trans (add_le_add (coeff_add _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left (w (pairArray44 (fun z => sameTrace44 D false T z.1 z.2))
    (pairArray44 (crossTrace44 D false false T)) (pairArray44 (crossTrace44 D false true T))
    (pairArray44 (crossTrace44 D true false T)) (pairArray44 (crossTrace44 D true true T))
    (pairArray44 (fun z => sameTrace44 D true T z.1 z.2))) (by positivity :
    0≤(Real.sqrt Vol)⁻¹)).trans_eq ?_
  simp only [pairArray44_length,sixTraces44,size44,rowHS]
  ring

theorem collect44_sum (D : J → J → ℂ) (T : Four) (q : J → J → ℂ)
    (i j k l : Fin 4) (f : J → J → J → J → Fin 4 → J)
    (left : ∀ u : Fin 4 → J,f (u i) (u j) (u k) (u l)=u)
    (right : ∀ a b x y,((f a b x y i,f a b x y j),(f a b x y k,f a b x y l))=((a,b),(x,y))) :
    (∑ u,D (u i) (u j)*q (u k) (u l)*T u)=
      ∑ u : Fin 2 → J,q (u 0) (u 1)*(∑ a,∑ b,D a b*T (f a b (u 0) (u 1))) := by
  let e : (Fin 4 → J) ≃ (J × J) × (J × J) :=
    ⟨fun u => ((u i,u j),(u k,u l)),fun z => f z.1.1 z.1.2 z.2.1 z.2.2,
      left,fun _ => right _ _ _ _⟩
  rw [sum_two_coordinates]
  have h := e.sum_comp (fun z => D z.1.1 z.1.2*q z.2.1 z.2.2*T (e.symm z))
  simp only [Equiv.symm_apply_apply] at h
  refine h.trans ?_
  rw [←Equiv.sum_comp (Equiv.prodComm (J × J) (J × J))]
  simp only [Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by dsimp [e]; ring

end
end SlabHeat3D.EulerSum
