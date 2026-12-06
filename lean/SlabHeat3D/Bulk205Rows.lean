import SlabHeat3D.Bulk205Roots
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ

def pick205 (b : Bool) : Matrix I J ℝ := fun i =>
  Sum.elim (fun j => if b then 0 else (1:Mat) i j) (fun j => if b then (1:Mat) i j else 0)

theorem pick_norm205 (b : Bool) : ‖(pick205 b : Matrix I J ℝ)‖≤1 := by
  apply op192 zero_le_one
  intro x
  cases b <;> simp [pick205,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero M] in
theorem pick_match205 (b : Bool) :
    Match205 depth205 phaseDepth205 0 (pick205 b : Matrix I J ℝ) (pick205 b) := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j q
  have ne : i≠site192 j := by
    unfold phaseDepth205 at q
    intro h
    rw [h] at q
    omega
  cases j <;> cases b <;> simp [site192] at ne <;> simp [pick205,ne]

theorem rows205 (A : Mat) : (siteReadingRow A false : Matrix I J ℝ)=A*pick205 false ∧
    (siteReadingRow A true : Matrix I J ℝ)=pick205 true := by
  constructor
  · ext i j
    change siteReadingRow A false i j=(A*pick205 false : Matrix I J ℝ) i j
    rw [Matrix.mul_apply]
    cases j <;> simp [siteReadingRow,chartEntry,pick205,Matrix.one_apply,mul_ite]
  · ext i j
    cases j <;> simp [siteReadingRow,chartEntry,pick205,Matrix.one_apply]

theorem blocks205 (A : Mat) :
    (pick205 false)ᵀ*A*pick205 true=up204 A ∧
    (pick205 true)ᵀ*A*pick205 false=low204 A := by
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [pick205,up204,low204,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem drag_norm205 : ‖(mom204 (Matrix.diagonal friction) : G)‖≤2 := by
  apply (mom_norm204 _).trans
  rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)]
  intro i
  unfold friction
  split_ifs <;> norm_num

omit [NeZero M] in
theorem drag_match205 :
    Match205 phaseDepth205 phaseDepth205 0 (mom204 (Matrix.diagonal friction) : G) 0 := by
  have e (i j : J) (q : 0<phaseDepth205 i ∨ 0<phaseDepth205 j) :
      mom204 (Matrix.diagonal friction) i j=0 := by
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    rename_i i j
    by_cases h : i=j
    · subst j
      simp [phaseDepth205,site192,depth205,endDepth] at q
      simp [mom204,friction,Fin.ext_iff,show i.1.val≠0 by omega,show i.1.val≠n by omega]
    · simp [mom204,h]
  exact ⟨fun i j q => ⟨e i j (by omega),rfl⟩,fun i j q => e i j q⟩

end
end SlabHeat3D.EulerSum
