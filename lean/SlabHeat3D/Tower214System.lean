import SlabHeat3D.Tower214Time
import SlabHeat3D.Poly211Physical
import SlabHeat3D.MovingDerivatives
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
local notation "E" => SlotLevel n M l

/-- The old layer is l+1. The new input is at i=0, of degree 2*l+4. -/
def damping214 (l K i : ℕ) : ℝ :=
  if i≤K then 0 else ((2*(l+i)+4:ℕ):ℝ)*Real.exp (2*(7/5:ℝ)^(i-K-1))

/-- The open polynomial is chosen independently of the input polynomial. -/
def drift214 (U : Mat) (ε : ℝ) (P Q : RealPoly211) : G :=
  (energyDriftMatrix U)ᵀ+ε^2 • board211 P Q (energyDriftMatrix U)ᵀ

/-- The bracket [j] is the sum of one-leg actions. -/
def grade214 (A : G) (j : ℕ) : ComplexSlots J (j+1) →L[ℝ] ComplexSlots J (j+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => slots203 x A
    map_add' := by
      intro x y
      funext t
      simp only [slots203,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,leg194,Pi.add_apply,
        mul_add,sum_add_distrib]
    map_smul' := by
      intro c x
      funext t
      simp only [slots203,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,leg194,Pi.smul_apply,
        RingHom.id_apply,Complex.real_smul,mul_left_comm _ (c:ℂ),mul_sum] }

def generator214 (l K i : ℕ) (A : G) :
    SlotLevel n M l i →L[ℝ] SlotLevel n M l i :=
  (n:ℝ) • grade214 A (2*(l+i)+3) - damping214 l K i • ContinuousLinearMap.id ℝ _

variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
local notation "A" => drift214 U ε P Q

/-- R24 (214). Each value only constructs the finite prefix through i.
The inverse energy root enters the true raise, independent of the auxiliary drift. -/
def state214 (U : Mat) (ε : ℝ) (P Q : RealPoly211) (K : ℕ) (H : E 0) (g : ℝ → ℂ) (i : ℕ) : ℝ → E i :=
  slotState (k:=l) U⁻¹ ε (fun i => generator214 l K i (drift214 U ε P Q)) (fun t => g t • H) i

local notation "Z" => state214 (n:=n) (M:=M) (l:=l) U ε P Q K
variable (H : SlotLevel n M l 0) {g : ℝ → ℂ}

theorem state_zero214 (g : ℝ → ℂ) (i : ℕ) : Z H g i 0=0 :=
  slot_state_initial (k:=l) U⁻¹ ε (fun i => generator214 l K i A) (fun t => g t • H) i

theorem state_cont214 (c : Continuous g) (i : ℕ) : Continuous (Z H g i) :=
  slot_state_cont (k:=l) U⁻¹ ε (fun i => generator214 l K i A) (fun t => g t • H) (c.smul continuous_const) i

theorem input214 (c : Continuous g) (t : ℝ) :
    HasDerivAt (Z H g 0)
      ((n:ℝ) • slots203 (Z H g 0 t) A - damping214 l K 0 • Z H g 0 t + g t • H) t :=
  slot_state_derivative (k:=l) U⁻¹ ε (fun i => generator214 l K i A) (fun t => g t • H) (c.smul continuous_const) 0 t

theorem rise214 (c : Continuous g) (i : ℕ) (t : ℝ) :
    HasDerivAt (Z H g (i+1))
      ((n:ℝ) • slots203 (Z H g (i+1) t) A - damping214 l K (i+1) • Z H g (i+1) t +
        ((n:ℝ)*ε) • complexRaise U⁻¹ (Z H g i t)) t :=
  slot_state_derivative (k:=l) U⁻¹ ε (fun i => generator214 l K i A) (fun t => g t • H) (c.smul continuous_const) (i+1) t

/-- Any number of time derivatives uses the same system and zero initial data. -/
theorem state_time214 {B : ℝ} (c : ContDiff ℝ ∞ g) (s : tsupport g ⊆ Ioo 0 B)
    (i m : ℕ) : iteratedDeriv m (Z H g i)=Z H (iteratedDeriv m g) i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    have z : iteratedDeriv m g 0=0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        (lt_irrefl (0:ℝ)) (s (frequency_derivative_support g m h)).1
    funext t
    apply HasDerivAt.deriv
    have lt (q : ℕ) : (q : WithTop ℕ∞)<∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q)
    refine slot_derivative214 (l:=l) (f:=fun r => iteratedDeriv m g r • H)
      (v:=fun r => iteratedDeriv (m+1) g r • H) U⁻¹ ε (fun j => generator214 l K j A)
      (by simp only [z,zero_smul])
      ((c.continuous_iteratedDeriv (m+1) (lt _).le).smul continuous_const) ?_ i t
    intro r
    rw [iteratedDeriv_succ]
    exact ((c.differentiable_iteratedDeriv m (lt m) r).hasDerivAt).smul_const H

end
end SlabHeat3D.EulerSum
