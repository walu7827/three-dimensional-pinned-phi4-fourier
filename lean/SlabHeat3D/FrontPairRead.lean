import SlabHeat3D.TrueGradeReturn
import SlabHeat3D.TwoPositionReturn
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


private def frontLayout (k : ℕ) : Fin 2 ⊕ Fin (k+1) ≃ Fin (k+3) :=
  finSumFinEquiv.trans (finCongr (by omega))

omit [NeZero M] in
theorem front_fill (s : LegPair (k+3)) (K : symmetricTensors J (k+3))
    (x y : J) (t : Fin (k+1) → J) :
    K.val (fillLegs s ![x,y] t)=K.val (slotCons x (slotCons y t)) := by
  let p := (pairLayout s).symm.trans (frontLayout k)
  have e : fillLegs s ![x,y] t=slotPerm p (slotCons x (slotCons y t)) := by
    funext i
    obtain ⟨a,rfl⟩ := (pairLayout s).surjective i
    change Sum.elim ![x,y] t ((pairLayout s).symm (pairLayout s a))=
      slotCons x (slotCons y t) (frontLayout k ((pairLayout s).symm (pairLayout s a)))
    rw [Equiv.symm_apply_apply]
    cases a with
    | inl i => fin_cases i <;> rfl
    | inr i =>
      have h : frontLayout k (.inr i)=i.succ.succ := by
        apply Fin.ext
        change 2+i.val=i.val+1+1
        omega
      rw [h]; simp [slotCons]
  rw [e,K.property p]

theorem position_read_front (A : Matrix I I ℝ) (s : LegPair (k+3))
    (K : symmetricTensors J (k+3)) (t : Fin (k+1) → J) (i : I) :
    sameSiteRead A s false false K.val (t,i)=
      ∑ y,∑ x,(energyPositionRow A i x:ℂ)*(energyPositionRow A i y:ℂ)*
        K.val (slotCons x (slotCons y t)) := by
  have e (a : J) : siteReadingRow A false i a=energyPositionRow A i a := by
    cases a <;> rfl
  rw [read_two_coordinates,sum_comm]
  simp_rw [e,front_fill s K]

theorem position_pair_mass (A : Matrix I I ℝ) (s : LegPair (k+3))
    (K : symmetricTensors J (k+3)) :
    cMass (sameSiteRead A s false false K.val)=
      sameSiteSq A (Complex.re ∘ K.val)+sameSiteSq A (Complex.im ∘ K.val) := by
  unfold cMass sameSiteSq
  rw [Fintype.sum_prod_type]
  refine (slot_sum_tail (d:=k) (fun t : Fin (k+1) → J =>
    ∑ i,‖sameSiteRead A s false false K.val (t,i)‖^2)).trans ?_
  simp only [←sum_add_distrib]
  apply sum_congr rfl; intro t _
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro z _
  rw [position_read_front,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.re_sum,Complex.im_sum,←Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,sameSitePair,Function.comp_apply,pow_two]

end
end SlabHeat3D
