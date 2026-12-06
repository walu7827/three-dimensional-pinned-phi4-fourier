import SlabHeat3D.Band204Bond
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
open Matrix
local notation "I" => Site n M
local notation "K" => physicalHartree n M p zero_le_one a s

/-- Coupling from the complementary layers into the band. -/
def edge204 (d : ℕ) (A : Mat) : Mat := mask204 d*A-mask204 d*A*mask204 d

private def link204 (d : ℕ) (i j : I) : Prop :=
  endDepth i.1≤d ∧ d<endDepth j.1 ∧
    (i.1.val+1=j.1.val ∨ j.1.val+1=i.1.val) ∧ i.2=j.2

omit [NeZero M] in
private theorem has204 {d : ℕ} (hn : 2*d+2<n) (j : I) (h : endDepth j.1=d+1) :
    ∃ i,link204 d i j := by
  unfold endDepth at h
  by_cases u : j.1.val=d+1
  · exact ⟨(⟨d,by omega⟩,j.2),⟨by simp [endDepth],by unfold endDepth; omega,Or.inl u.symm,rfl⟩⟩
  · exact ⟨(⟨j.1.val+1,by omega⟩,j.2),⟨by unfold endDepth; dsimp; omega,by unfold endDepth; omega,Or.inr rfl,rfl⟩⟩

private theorem edge_entry204 (d : ℕ) (i j : I) :
    (link204 d i j → edge204 d K i j= -1) ∧
      (edge204 d K i j≠0 → link204 d i j) := by
  simp only [edge204,mask204,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,link204]
  by_cases u : endDepth i.1≤d
  · by_cases v : endDepth j.1≤d
    · simp [u,v,not_lt_of_ge v]
    have ne : i.1.val≠j.1.val := by unfold endDepth at *; omega
    rw [between204 p a s ne]
    simp [u,v,lt_of_not_ge v]
  · simp [u]

/-- On a sufficiently thick slab the two fronts are disjoint. The
normal coupling has exactly one coefficient −1 per new column. -/
theorem edge_square204 {d : ℕ} (hn : 2*d+2<n) :
    (edge204 d K)ᵀ*edge204 d K=mask204 (d+1)-mask204 d := by
  ext j l
  rw [Matrix.mul_apply,Matrix.sub_apply]
  simp only [transpose_apply]
  by_cases e : j=l
  · subst l
    rw [mask204,mask204,diagonal_apply_eq,diagonal_apply_eq]
    by_cases w : endDepth j.1=d+1
    · obtain ⟨i,h⟩ := has204 hn j w
      rw [sum_eq_single i,(edge_entry204 p a s d i j).1 h]
      · simp [w]
      · intro b _ ne
        have z : edge204 d K b j=0 := by
          by_contra g
          have q := (edge_entry204 p a s d b j).2 g
          apply ne
          refine Prod.ext (Fin.ext ?_) (q.2.2.2.trans h.2.2.2.symm)
          unfold link204 endDepth at q h
          omega
        rw [z,zero_mul]
      · simp
    · rw [sum_eq_zero]
      · split_ifs <;> first | ring1 | exfalso; omega
      · intro i _
        have z : edge204 d K i j=0 := by
          by_contra g
          have q := (edge_entry204 p a s d i j).2 g
          unfold link204 endDepth at q
          unfold endDepth at w
          omega
        rw [z,zero_mul]
  · rw [mask204,mask204,diagonal_apply_ne _ e,diagonal_apply_ne _ e,sub_self]
    refine sum_eq_zero fun i _ => ?_
    by_contra g
    have q := (edge_entry204 p a s d i j).2 (left_ne_zero_of_mul g)
    have v := (edge_entry204 p a s d i l).2 (right_ne_zero_of_mul g)
    apply e
    refine Prod.ext (Fin.ext ?_) (q.2.2.2.symm.trans v.2.2.2)
    unfold link204 endDepth at q v
    omega

end
end SlabHeat3D.EulerSum
