import SlabHeat3D.Crossing229Physical
import SlabHeat3D.PacketNormBounds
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

local notation "L" => Fin n × Face M
local notation "Rows" => Matrix (Site n M) (SlabCoord (Site n M)) ℂ
local notation "Sq" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ

variable {α β : Type*} [Fintype α] [Fintype β]

theorem restrict231 (e : α → β) (h : Function.Injective e) (x : β → ℂ) :
    cLength (fun i => x (e i))≤cLength x := by
  classical
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [←sum_image (f:=fun i => ‖x i‖^2) h.injOn]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem dot231 (x y : α → ℂ) : ‖x ⬝ᵥ y‖≤cLength x*cLength y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem ends231 (x : I → ℂ) :
    cLength (plus229 x)≤2*cLength x ∧ cLength (jump229 x)≤2*cLength x := by
  let l := fun b : L => (b.1.castSucc,b.2)
  let r := fun b : L => (b.1.succ,b.2)
  have a := restrict231 l (by intro i j h; simpa [l,Prod.ext_iff] using h) x
  have b := restrict231 r (by intro i j h; simpa [r,Prod.ext_iff] using h) x
  rw [two_mul]
  exact ⟨(coeff_add (fun i => x (l i)) (fun i => x (r i))).trans (add_le_add a b),
    (coeff_sub (fun i => x (r i)) (fun i => x (l i))).trans (add_le_add b a)⟩

theorem bond_bound231 (x y : I → ℂ) : ‖bond229 x y‖≤2*cLength x*cLength y := by
  rw [bond229,norm_mul,norm_div,norm_neg,norm_one,Complex.norm_ofNat]
  have h := (dot231 _ _).trans (mul_le_mul (ends231 x).1 (ends231 y).2
    (coeff_nonneg _) (by have := coeff_nonneg x; positivity))
  linarith only [h]

theorem weight_bound231 (i : Fin (n+1)) : |weight229 i|≤1/2 := by
  have e : (i.val:ℝ)/n≤1 := by
    by_cases a : n=0
    · simp [a]
    have m : (i.val:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact div_le_one_of_le₀ m (by positivity)
  have p : (0:ℝ)≤ (i.val:ℝ)/n := by positivity
  unfold weight229
  rw [abs_le]
  constructor <;> linarith

theorem layer_bound231 (x y : I → ℂ) : ‖layer229 x y‖≤1/2*cLength x*cLength y := by
  refine (dot231 _ _).trans (mul_le_mul_of_nonneg_right (packet_diag_bound (by norm_num) ?_)
    (coeff_nonneg _))
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (weight_bound231 _) (norm_nonneg _)

end
end SlabHeat3D
