import SlabHeat3D.Four148Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Rows" => Fin 4 → J → ℂ
local notation "O" => Offset n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

def component148 (b : Bool) (j : S) : J := if b then .inr j else .inl j

def shifted148 (R : J → ℂ) (b : Bool) (d : O) (l : S) :=
  ∑ j,if offset l j=d then R (component148 b j) else 0

theorem shifted148_at (R : J → ℂ) (b : Bool) (l j : S) :
    shifted148 R b (offset l j) l=R (component148 b j) := by
  simp [shifted148,(offset_right l).eq_iff]

def displacement148 (μ : Measure Ph) (R : Rows) (l : S) :=
  ∑ b : Fin 3 → Bool,∑ d : Fin 3 → O,
    blockWeight (anchored148 μ b) d l*∏ i,shifted148 (R i.succ) (b i) (d i) l

theorem displacement148_sum (μ : Measure Ph) (R : Rows) (l : S) :
    displacement148 μ R l=
      ∑ z : Fin 3 → J,cumulant148 1 μ (slotCons (.inl l) z)*∏ i,R i.succ (z i) := by
  rw [←(componentAssignments (Fin 3)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [blockWeight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [sum_ite_eq,Finset.mem_univ,if_true,offsets,shifted148_at]
  rfl

/-- R17 §3 on both mixed classes. No division by a repeated-site
multiplicity. Offsets with no site in the slab contribute zero. -/
theorem readFour148_offsets (R : Rows) (l : S)
    (h : R 0=fun j => (energyPositionRow U⁻¹ l j:ℂ)) :
    readFour148 U G R=displacement148 G (nativeFour148 U R) l := by
  rw [readFour148_chart p a s,displacement148_sum]
  let Y := nativeFour148 U R
  have e : Y 0=fun j => if j=Sum.inl l then 1 else 0 := by
    unfold Y nativeFour148
    rw [h,nativeFour148_position p a s]
  unfold readFour148
  rw [←(Fin.consEquiv (fun _ : Fin 4 => J)).sum_comp,Fintype.sum_prod_type]
  change (∑ j,∑ z : Fin 3 → J,cumulant148 1 G (slotCons j z)*
    ∏ i,Y i (slotCons j z i))=_
  simp only [Fin.prod_univ_succ (n:=3),slotCons,Fin.cons_zero,Fin.cons_succ,e]
  rw [Fintype.sum_eq_single (Sum.inl l)]
  · simp only [if_true,one_mul]
    rfl
  · intro j hj
    simp [hj]

end
end SlabHeat3D.EulerSum
