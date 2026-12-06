import SlabHeat3D.Return197Six
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ
local notation "U" => ComplexSlots J (k+1)

/-- R22 §5. Momentum is read at i. The output at p is momentum for
K(t), position for K_q. In the latter case the time is zero. -/
def kernel197 (B : Mat) (t : ℝ) (b : Bool) : Matrix J J ℝ :=
  fun x y => Sum.elim (fun _ => 0) (fun i =>
    ∑ p,siteReadingRow B⁻¹ b p x * positionReading B B⁻¹ t p i ^ 3) y

theorem kernel_entry197 (B : Mat) (t : ℝ) (b : Bool) (x y : J) :
    kernel197 B t b x y=∑ p,∑ i,
      siteReadingRow B⁻¹ b p x * positionReading B B⁻¹ t p i ^ 3 *
        siteReadingRow B⁻¹ true i y := by
  cases y <;> simp [kernel197,siteReadingRow,chartEntry,mul_ite]

theorem position_kernel198 (B : Mat) (x y : J) :
    kernel197 B 0 false x y=∑ p,∑ i,
      energyPositionRow B⁻¹ p x * (energyPositionRow B⁻¹ p ⬝ᵥ energyPositionRow B⁻¹ i)^3 *
        siteReadingRow B⁻¹ true i y := by
  rw [kernel_entry197]
  simp [position_site_row,positionReading,oneCoefficientFlow]

/-- One exceptional slot. Every other slot undergoes the full
coefficient propagation, which becomes the identity at time zero. -/
def entry197 (B : Mat) (t : ℝ) (b : Bool) (h : Fin (k+1)) (v u : Fin (k+1) → J) :=
  ∏ r,if r=h then kernel197 B t b (v r) (u r) else coefficientEntry B t (v r) (u r)

def leg197 (B : Mat) (t : ℝ) (b : Bool) (h : Fin (k+1)) : U →ₗ[ℂ] U where
  toFun X v := ∑ u,(entry197 B t b h v u:ℂ)*X u
  map_add' X Y := by funext v; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c X := by
    funext v
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- T_m(t) for b=true and Q_m for b=false, t=0. -/
def action197 (B : Mat) (t : ℝ) (b : Bool) : U →ₗ[ℂ] U :=
  ∑ h,leg197 B t b h

theorem head197 (B : Mat) (t : ℝ) (b : Bool) (X : U) (v : Fin (k+1) → J) :
    leg197 B t b 0 X v=∑ i,(kernel197 B t b (v 0) (.inr i):ℂ)*
      propagateSlots B t (complexMomentumSlice X i) (slotTail v) := by
  change (∑ u,(entry197 B t b 0 v u:ℂ)*X u)=_
  rw [sum_slot_head,Fintype.sum_sum_type]
  have eq (x : J) (w : Fin k → J) :
      entry197 B t b 0 v (slotCons x w)=kernel197 B t b (v 0) x *
        tensorEntry (coefficientEntry B t) (slotTail v) w := by
    rw [entry197,Fin.prod_univ_succ]
    simp only [if_true,Fin.succ_ne_zero,ite_false,slot_head_cons]
    rfl
  simp only [eq,Complex.ofReal_mul,propagateSlots,mul_sum,mul_assoc]
  have z (i : S) : kernel197 B t b (v 0) (.inl i)=0 := rfl
  simp only [z,Complex.ofReal_zero,zero_mul,sum_const_zero,zero_add,complexMomentumSlice]

end
end SlabHeat3D.EulerSum
