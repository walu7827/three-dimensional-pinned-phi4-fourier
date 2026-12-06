import SlabHeat3D.Polar206Exchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

private theorem next_depth206 (x : Fin (n+1)) :
    endDepth (x+1)≤endDepth x+1 ∧ endDepth x≤endDepth (x+1)+1 := by
  induction x using Fin.lastCases with
  | last =>
    rw [show Fin.last n+1=0 from (finRotate_succ_apply _).symm.trans finRotate_last]
    simp [endDepth]
  | cast j =>
    rw [show j.castSucc+1=j.succ from (finRotate_succ_apply _).symm.trans (finRotate_of_lt j.isLt)]
    simp only [endDepth,Fin.val_castSucc,Fin.val_succ]
    omega

private theorem shift_depth206 (x : Fin (n+1)) (z : ℤ) :
    endDepth (x+(z:Fin (n+1)))≤endDepth x+z.natAbs ∧ endDepth x≤endDepth (x+(z:Fin (n+1)))+z.natAbs := by
  have a (y : Fin (n+1)) (m : ℕ) :
      endDepth (y+(m:Fin (n+1)))≤endDepth y+m ∧ endDepth y≤endDepth (y+(m:Fin (n+1)))+m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,←add_assoc]
      have b := next_depth206 (y+(m:Fin (n+1)))
      omega
  cases z with
  | ofNat m => simpa using a x m
  | negSucc m =>
    have b := a (x-((m+1:ℕ):Fin (n+1))) (m+1)
    rw [sub_add_cancel] at b
    rw [show (Int.negSucc m).natAbs=m+1 from rfl]
    simpa [Int.negSucc_eq,sub_eq_add_neg] using b.symm

def real_poly206 (P : SpatialPolynomial) : G := Matrix.of fun i j => (P.matrix i j).re

/-- A periodic shift can cross a face. Its absolute normal displacement
still bounds the change in distance to the nearer face. -/
theorem width206 (P : SpatialPolynomial) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M],Match205 phaseDepth205 phaseDepth205 r
      (real_poly206 P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (real_poly206 P) := by
  let r := ∑ l,(P.terms l).normal.natAbs
  refine ⟨r,fun n M _ => ⟨?_,fun _ _ _ => rfl⟩⟩
  intro i j h
  have e (l) : modeMatrix (P.terms l) i j=0 := by
    unfold modeMatrix
    split
    · split
      next eq =>
        exfalso
        subst j
        have b : (P.terms l).normal.natAbs≤r :=
          single_le_sum (f:=fun u => (P.terms u).normal.natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
        have u := shift_depth206 (packetSite i).1 (P.terms l).normal
        have z (s : Bool) (y : Site n M) : phaseDepth205 (energyIndex s y)=endDepth y.1 := by
          cases s <;> rfl
        rw [z] at h
        change endDepth (packetSite i).1+r<endDepth ((packetSite i).1+((P.terms l).normal:Fin (n+1))) ∨
          endDepth ((packetSite i).1+((P.terms l).normal:Fin (n+1)))+r<endDepth (packetSite i).1 at h
        omega
      · rfl
    · rfl
  simp [real_poly206,SpatialPolynomial.matrix,slabQuantize,e]

end
end SlabHeat3D.EulerSum
