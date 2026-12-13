import SlabHeat3D.Crossing231Freeze
import SlabHeat3D.NormalTranslation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

open PacketTopology
open scoped ComplexConjugate

local notation "L" => Fin n × Face M

def lo231 (x : I → ℂ) (b : L) := x (b.1.castSucc,b.2)
def hi231 (x : I → ℂ) (b : L) := x (b.1.succ,b.2)

theorem lo_bound231 (x : I → ℂ) : cLength (lo231 x)≤cLength x :=
  restrict231 (fun b : L => (b.1.castSucc,b.2)) (by intro i j h; simpa [Prod.ext_iff] using h) x

theorem lo_error231 (hn : 0<n) (X : ℝ) (x : I → ℂ) :
    (1-X)^2*(cMass x-cMass (lo231 x))≤cMass (osc231 X x) := by
  have w : weight229 (Fin.last n)-(1/2-X)= -(1-X) := by
    have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [weight229,Fin.val_last,div_self h]
    ring
  simp only [cMass,Fintype.sum_prod_type,lo231]
  rw [Fin.sum_univ_castSucc,add_sub_cancel_left,Fin.sum_univ_castSucc,mul_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  rw [osc231,norm_mul,←Complex.ofReal_sub,w,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,abs_neg,sq_abs]

open Fin.CommRing in
theorem step_bound231 (p : Face M) (x : Fin (n+1) → ℂ) (k : WaveCircle) :
    cLength (hi231 (flightLift p x)-fourier 1 k • lo231 (flightLift p x))≤
      cLength (fun r => x (r+(1:ℤ))-fourier 1 k*x r) := by
  let y := fun r => x (r+(1:ℤ))-fourier 1 k*x r
  have e : hi231 (flightLift p x)-fourier 1 k • lo231 (flightLift p x)=
      lo231 (flightLift p y) := by
    funext b
    have h : b.1.castSucc+1=b.1.succ := (finRotate_succ_apply _).symm.trans (finRotate_of_lt b.1.isLt)
    simp only [hi231,lo231,flightLift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,y,Int.cast_one,h]
    ring
  rw [e]
  exact (lo_bound231 _).trans_eq (flight_lift_length _ _)

end
end SlabHeat3D
