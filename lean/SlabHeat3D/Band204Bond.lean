import SlabHeat3D.Band204Blocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix
local notation "I" => Site n M
local notation "K" => physicalHartree n M p zero_le_one a s

omit [NeZero M] in
private theorem ordered204 {i j : I} (h : i.1.val<j.1.val) (e : SlabBond n M)
    (q : slabIncidence e i*slabIncidence e j≠0) :
    (slabBondEnds e).1=i ∧ (slabBondEnds e).2=j := by
  have v : (slabBondEnds e).1.1.val≤(slabBondEnds e).2.1.val := by
    rcases e with ⟨l,b⟩|b|b <;> simp [slabBondEnds]
  simp only [slabIncidence,Pi.sub_apply,Pi.single_apply] at q
  split_ifs at q <;> grind

private theorem normal204 {i j : I} (h : i.1.val<j.1.val) :
    (K) i j=if i.1.val+1=j.1.val ∧ i.2=j.2 then -1 else 0 := by
  have ne : i≠j := by rintro rfl; omega
  rw [physicalHartree,hartreeMatrix,Matrix.add_apply,diagonal_apply_ne _ ne,zero_add,
    one_smul,Matrix.mul_apply]
  simp only [transpose_apply]
  let l : Fin n := ⟨i.1.val,by omega⟩
  let b : SlabBond n M := .inl (l,i.2)
  have nz (e : SlabBond n M) (u : slabIncidence e i*slabIncidence e j≠0) :
      e=b ∧ i.1.val+1=j.1.val ∧ i.2=j.2 := by
    obtain ⟨r,t⟩ := ordered204 h e u
    rcases e with ⟨k,c⟩|c|c <;>
      simp only [slabBondEnds,Prod.ext_iff,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at r t
    · have z : k=l := Fin.ext r.1
      have ci : c=i.2 := Prod.ext r.2.1 r.2.2
      exact ⟨by simp [b,z,ci],by omega,ci.symm.trans (Prod.ext t.2.1 t.2.2)⟩
    · omega
    · omega
  split
  next v =>
    rw [sum_eq_single b]
    · have w : slabBondEnds b=(i,j) := by
        simp [b,l,slabBondEnds,Prod.ext_iff,v.1,v.2]
      simp [slabIncidence,w,ne,Ne.symm ne]
    · exact fun e _ he => Classical.byContradiction fun q => he (nz e q).1
    · simp
  next v => exact sum_eq_zero fun e _ => Classical.byContradiction fun q => v (nz e q).2

/-- The only coupling between distinct normal layers is the original
unit spring. Periodic transverse loops do not affect this coefficient. -/
theorem between204 {i j : I} (h : i.1.val≠j.1.val) :
    (K) i j=if (i.1.val+1=j.1.val ∨ j.1.val+1=i.1.val) ∧ i.2=j.2 then -1 else 0 := by
  rcases lt_or_gt_of_ne h with u|u
  · rw [normal204 p a s u]
    split_ifs <;> grind
  · have w : (K)ᵀ=K := by
      rw [←physical_energy_root_square p zero_le_one a s,transpose_mul,
        forward_root_symmetric p zero_le_one a s]
    rw [show (K) i j=(K)ᵀ j i from rfl, w, normal204 p a s u]
    split_ifs <;> grind

end
end SlabHeat3D.EulerSum
