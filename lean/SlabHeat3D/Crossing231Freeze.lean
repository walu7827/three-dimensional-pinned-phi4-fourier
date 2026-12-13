import SlabHeat3D.Crossing231Uniform
import SlabHeat3D.Crossing231Position
import SlabHeat3D.PacketPosition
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

def osc231 (X : ℝ) (v : I → ℂ) := fun i => ((weight229 i.1:ℂ)-(↑(1/2-X:ℝ):ℂ))*v i

theorem osc_bound231 {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (v : I → ℂ) :
    cLength (osc231 X v)≤cLength v := by
  rw [←one_mul (cLength v)]
  apply packet_diag_bound zero_le_one
  intro i
  rw [osc231,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  obtain ⟨a,b⟩ := abs_le.mp (weight_bound231 i.1)
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem osc_approx231 {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (x y : I → ℂ) (a : ℂ) :
    cLength (osc231 X x)≤cLength (x-a • y)+‖a‖*cLength (osc231 X y) := by
  have h := (coeff_add (osc231 X (x-a • y)) (a • osc231 X y)).trans
    (add_le_add (osc_bound231 hx _) (coeff_smul a _).le)
  convert h using 2
  funext i
  simp only [osc231,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem osc_normal231 (hn : 0<n) (X : ℝ) (p : Face M) (x : Fin (n+1) → ℂ) :
    cLength (osc231 X (flightLift p x))≤
      cLength (fun r => ((X:ℂ)-(rowPosition r:ℂ))*x r)+(1/(n:ℝ))*cLength x := by
  let e := fun r : Fin (n+1) => ((rowPosition r:ℂ)/n)*x r
  have h : cLength e≤(1/(n:ℝ))*cLength x := by
    apply packet_diag_bound (by positivity)
    intro i
    rw [show e i=_*x i from rfl,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (row_position_mem i).1]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (row_position_mem i).2 (by positivity)) (norm_nonneg _)
  let y := fun r => ((X:ℂ)-(rowPosition r:ℂ))*x r
  have a : osc231 X (flightLift p x)=flightLift p (y-e) := by
    have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    have dn : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    funext i
    simp only [osc231,flightLift,weight229,Pi.sub_apply,y,e,rowPosition]
    push_cast
    field_simp
    ring
  rw [a,flight_lift_length]
  exact (coeff_sub _ _).trans (add_le_add le_rfl h)

end
end SlabHeat3D
