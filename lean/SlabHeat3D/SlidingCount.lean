import SlabHeat3D.RowCharacter
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
/-- Indicator of the first L residues. The starts will range over the whole cycle. -/
def slideBit (L : ℕ) (r : N) : ℝ := if r.val<L then 1 else 0

theorem slide_count {L : ℕ} (h : L≤n+1) :
    ∑ r : N,slideBit L r=(L:ℝ) := by
  unfold slideBit
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<L then (1:ℝ) else 0),sum_boole]
  have e : (range (n+1)).filter (· < L)=range L := by
    ext i
    simp only [mem_filter,Finset.mem_range]
    omega
  rw [e,card_range]

private theorem slide_one {L : ℕ} (pos : 0<L) (h : L≤n+1) :
    ∑ r : N,|slideBit L (r+1)-slideBit L r|≤2 := by
  let z : N := ⟨L-1,by omega⟩
  calc
    _ ≤ ∑ r : N,((if r=Fin.last n then (1:ℝ) else 0)+(if r=z then 1 else 0)) := by
      apply sum_le_sum
      intro r _
      unfold slideBit
      rw [Fin.val_add_one]
      have ez : r=z ↔ r.val=L-1 := Fin.ext_iff
      simp only [ez]
      split_ifs <;> norm_num <;> omega
    _ = 2 := by simp [sum_add_distrib]; norm_num

private theorem slide_nat {L : ℕ} (pos : 0<L) (h : L≤n+1) (k : ℕ) :
    ∑ r : N,|slideBit L (r+(k:N))-slideBit L r|≤2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := Equiv.sum_comp (Equiv.addRight (k:N)) (fun r => |slideBit L (r+1)-slideBit L r|)
    calc
      _ ≤ ∑ r : N,(|slideBit L (r+(k:N)+1)-slideBit L (r+(k:N))|+
          |slideBit L (r+(k:N))-slideBit L r|) := by
        apply sum_le_sum
        intro r _
        rw [Nat.cast_succ,←add_assoc]
        exact abs_sub_le _ _ _
      _ ≤ 2+2*(k:ℝ) := by
        rw [sum_add_distrib]
        exact add_le_add (t.le.trans (slide_one pos h)) ih
      _ = _ := by push_cast; ring

/-- The symmetric difference estimate also holds for shifts longer than
one period and for negative shifts. -/
theorem slide_crossings {L : ℕ} (pos : 0<L) (h : L≤n+1) (k : ℤ) :
    ∑ r : N,|slideBit L (r+(k:N))-slideBit L r|≤2*|(k:ℝ)| := by
  rcases le_or_gt 0 k with hk|hk
  · have t := slide_nat pos h k.toNat
    rw [←Int.cast_natCast,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hk] at t
    rwa [abs_of_nonneg (show 0≤(k:ℝ) by exact_mod_cast hk)]
  have p : 0≤ -k := by omega
  have t := slide_nat pos h (-k).toNat
  rw [←Equiv.sum_comp (Equiv.subRight (k:N))
    (fun r => |slideBit L (r+(k:N))-slideBit L r|)]
  change (∑ r : N,|slideBit L (r-(k:N)+(k:N))-slideBit L (r-(k:N))|)≤_
  simp only [sub_add_cancel]
  simp_rw [abs_sub_comm (slideBit L _) (slideBit L (_-(k:N)))]
  rw [←Int.cast_natCast,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg p] at t
  simpa [sub_eq_add_neg,abs_of_neg (show (k:ℝ)<0 by exact_mod_cast hk)]
    using t

end
end SlabHeat3D
