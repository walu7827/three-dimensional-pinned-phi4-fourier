import SlabHeat3D.TimedReading
import SlabHeat3D.SlotPropagation
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


theorem read_weight_shift (B : Mat) (t h : ℝ) (c : Fin 2 → Bool) (i : I) (b : Fin 2 → J) :
    (readWeight B (t+h) c i b:ℂ)=
      ∑ a,(readWeight B h c i a:ℂ)*(tensorEntry (coefficientEntry B t) a b:ℂ) := by
  rw [sum_two_coordinates]
  simp only [readWeight,tensorEntry,Fin.prod_univ_two,reading_row_add,Complex.ofReal_mul,
    Complex.ofReal_sum,Matrix.cons_val_zero,Matrix.cons_val_one,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

/-- Read two legs after a full propagation. Their time becomes t+h.
Exactly the d complementary legs are propagated for time t. -/
theorem timed_read_propagate (B : Mat) (t h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J k) (v : Fin d → J) (i : I) :
    timedRead B h e c (propagateSlots B t K) (v,i)=
      propagateSlots B t (fun w => timedRead B (t+h) e c K (w,i)) v := by
  have x (a : Fin 2 → J) : propagateSlots B t K (putMarks e a v)=
      ∑ w,∑ b,(tensorEntry (coefficientEntry B t) a b:ℂ)*
        (tensorEntry (coefficientEntry B t) v w:ℂ)*K (putMarks e b w) := by
    rw [propagateSlots,sum_marks e,sum_comm]
    simp only [tensor_marks,Complex.ofReal_mul]
  simp only [timedRead,x,read_weight_shift,mul_sum,sum_mul]
  rw [propagateSlots,sum_comm]
  apply sum_congr rfl; intro w _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro b _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem timed_read_propagate_mass {t : ℝ} (ht : 0≤t) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J k) :
    cMass (timedRead U h e c (propagateSlots U t K))≤cMass (timedRead U (t+h) e c K) := by
  unfold cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun v i => ‖timedRead U (t+h) e c K (v,i)‖^2)]
  simp_rw [timed_read_propagate]
  exact sum_le_sum fun i _ => propagate_contract hν hg he hs ht (fun v => timedRead U (t+h) e c K (v,i))

end
end SlabHeat3D
