import SlabHeat3D.Return44TrueGap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ
local notation "Tensor" => ComplexSlots J 4

/-- The four cross pairs of the ordered tensor e,e,y,z. The two
uncontracted slots remain in their original order. -/
def crossSlots44 {X : Type*} (u v : Bool) (a b x y : X) : Fin 4 → X :=
  ![if u then x else a,if u then a else x,if v then y else b,if v then b else y]

def crossTrace44 (D : Quad) (u v : Bool) (T : Tensor) (p : J × J) :=
  ∑ a,∑ b,D a b*T (crossSlots44 u v a b p.1 p.2)

def crossBlock44 (D : Quad) (C : S → S → ℂ) (Y Z : Rows) :=
  rowJoin (fun x i => rowJoin (fun i l => C i l*(∑ b,D (.inl l) b*Y i b))
    (fun x l => pos44 l x) i x) (fun y i => Z i y)

theorem swap44_sums {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → X → Y → Z → ℂ) :
    (∑ a,∑ b,∑ i,∑ l,f a b i l)=∑ i,∑ l,∑ a,∑ b,f a b i l := by
  rw [show (∑ a,∑ b,∑ i,∑ l,f a b i l)=∑ a,∑ i,∑ b,∑ l,f a b i l from
    sum_congr rfl fun _ _ => sum_comm,sum_comm]
  exact sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem cross_block44_eq (D : Quad) (C : S → S → ℂ) (Y Z : Rows) (u v : Bool) (p : J × J) :
    crossTrace44 D u v (fun b => block44 C Y Z (b 0,b 1) (b 2,b 3)) p=
      crossBlock44 D C (if v then Z else Y) (if v then Y else Z) p.1 p.2 := by
  let f := fun (a b : J) (i l : S) =>
    let d := crossSlots44 u v a b p.1 p.2
    D a b*(C i l*(pos44 l (d 0)*pos44 l (d 1)*Y i (d 2)*Z i (d 3)))
  simp only [crossTrace44,block44_entry,mul_sum]
  change (∑ a,∑ b,∑ i,∑ l,f a b i l)=_
  rw [swap44_sums]
  simp only [crossBlock44,rowJoin,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (.inl l)]
  · cases u <;> cases v <;>
      simp [f,crossSlots44,show pos44 l (.inl l)=1 by simp [pos44] ] <;> ring
  · intro a _ h
    cases u <;> simp [f,crossSlots44,pos44,Ne.symm h]
  · simp

theorem cross_block44_hs (D : Quad) (C : S → S → ℂ) {Y Z : Rows} {K L : ℝ}
    (k : 0≤K) (d : 0≤L) (z : ReturnFrame Z K)
    (m : ∀ i l,‖∑ b,D (.inl l) b*Y i b‖≤L) :
    rowHS (crossBlock44 D C Y Z)≤K*(L*rowHS C) := by
  let A := fun i l => C i l*(∑ b,D (.inl l) b*Y i b)
  have h : rowHS A≤L*rowHS C := by
    apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg d (row_hs_nonneg _))).mp
    rw [row_hs_sq,mul_pow,row_hs_sq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    dsimp only [A]
    rw [norm_mul,mul_comm ‖C i l‖]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (m i l) (norm_nonneg _)) 2
      |>.trans_eq (mul_pow _ _ _)
  apply (row_join_hs _ k (return_frame_flip k z)).trans
  apply mul_le_mul_of_nonneg_left _ k
  rw [row_hs_flip]
  exact (row_join_hs A zero_le_one (return_frame_flip zero_le_one pos44_frame)).trans
    ((one_mul _).le.trans h)

end
end SlabHeat3D.EulerSum
