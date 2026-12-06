import SlabHeat3D.Multi194Taylor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {h R : ℝ}

variable {k l d : ℕ}
local notation "L" => Fin k ⊕ Fin l
local notation "S" => (Finset.univ : Finset L)

def distance194 (i j : Fin l) (y : Fin l → J) :=
  slabDistance (componentSite (y i)) (componentSite (y j))

def matrix194 (q : Finpartition S) (second : Bool) (x : Fin k → J) (y : Fin l → J) :=
  residual194 second (rawPart194 p a s q (Sum.elim x y))

variable {q : Finpartition (univ : Finset (Fin k ⊕ Fin l))}
    (hq : q ∈ crossingPartitions (leftLabels (Fin k) (Fin l)) univ)
    {B : Finset (Fin k ⊕ Fin l)} (hb : B ∈ q.parts)
    {i j : Fin l} (hi : Sum.inr i ∈ B) (hj : Sum.inr j ∈ B)
include hq hb hi hj

/-- Schur on the far part only. Both sums use the same retained
distance, including columns where both marked values are fixed. -/
theorem schur194 (second : Bool) (R : ℝ) :
    ArrayOperatorBound (fun (x : Fin k → J) (y : Fin l → J) => if R≤distance194 i j y then matrix194 p a s q second x y else 0)
      (power194 second ε*(Real.exp (-rate194 ν (S).card*R)*tailBudget194 ν q)) := by
  have cp := mul_nonneg (power_pos194 a second)
    (mul_nonneg (Real.exp_pos (-rate194 ν (S).card*R)).le (budget_pos194 p q))
  apply absolute_rows_operator _ cp
  · intro x
    let P := fun y : Fin l → J => R≤distance194 i j y
    have e (y : Fin l → J) : |if P y then matrix194 p a s q second x y else 0|=
        if P y then |matrix194 p a s q second x y| else 0 := by split <;> simp
    change (∑ y,|if P y then matrix194 p a s q second x y else 0|)≤_
    simp_rw [e]
    rw [←sum_filter,sum_subtype _ (p:=P) (fun _ => by simp)]
    refine row_tail194 p a s q (fun y : Subtype P => Sum.elim x y.val) ?_
      (fun u v eq => Subtype.ext (funext fun r => eq (.inr r) (mem_univ _)))
      hb hi hj (fun y => y.property) second
    intro b h
    obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := mem_crossing.mp hq b h
    obtain ⟨d,_,rfl⟩ := mem_map.mp (mem_inter.mp hr).2
    exact ⟨_,(mem_inter.mp hr).1,t,(mem_sdiff.mp ht).1,
      fun e => (mem_sdiff.mp ht).2 (e ▸ (mem_inter.mp hr).2),x d,fun _ => rfl⟩
  intro y
  by_cases far : R≤distance194 i j y
  · simp only [if_pos far]
    refine row_tail194 p a s q (fun x => Sum.elim x y) ?_
      (fun u v eq => funext fun r => eq (.inl r) (mem_univ _)) hb hi hj (fun _ => far) second
    intro b h
    obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := mem_crossing.mp hq b h
    cases t with
    | inl d => exact False.elim ((mem_sdiff.mp ht).2 (by simp [leftLabels]))
    | inr d =>
      exact ⟨_,(mem_sdiff.mp ht).1,r,(mem_inter.mp hr).1,
        fun e => (mem_sdiff.mp ht).2 (e.symm ▸ (mem_inter.mp hr).2),y d,fun _ => rfl⟩
  simpa only [if_neg far,abs_zero,sum_const_zero] using cp

end
end SlabHeat3D.EulerSum
