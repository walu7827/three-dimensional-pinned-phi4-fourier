import SlabHeat3D.Polar206Grid
import SlabHeat3D.Poly211Shift
import SlabHeat3D.Poly211Symbol
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix Bool Bool ℂ

open private action_sub206 action_mul206 from SlabHeat3D.Polar206Grid

private theorem add_action211 {A B : G} {F H : PacketPoint → Mat}
    (a : BareGridAction 0 (complexStiffness A) F)
    (b : BareGridAction 0 (complexStiffness B) H) :
    BareGridAction 0 (complexStiffness (A+B)) (fun z => F z+H z) := by
  have e : complexStiffness (A+B)=complexStiffness A+complexStiffness B := by
    ext; simp [complexStiffness]
  intro v k i
  rw [e,add_mulVec]
  simp only [Matrix.add_apply,add_mul,sum_add_distrib,←a v k i,←b v k i]
  simp only [gridPair,gridTransform,Pi.add_apply,mul_add,sum_add_distrib]

private theorem const_action211 (r : ℝ) :
    BareGridAction 0 (complexStiffness (r • (1:G))) (fun _ => (r:ℂ) • (1:Mat)) := by
  have e : complexStiffness (r • (1:G))=(r:ℂ) • (1:Matrix J J ℂ) := by
    ext i j
    simp [complexStiffness,Matrix.one_apply,apply_ite Complex.ofReal]
  intro v k i
  rw [e,Matrix.smul_mulVec,one_mulVec]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  simp only [gridPair,gridTransform,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

include p in
private theorem square_action211 :
    BareGridAction 0 (complexStiffness (-((bareSpin ν : G)ᵀ*(bareSpin ν)ᵀ)))
      (fun z => ((bareFrequency ν (0,z.2)^2:ℝ):ℂ) • (1:Mat)) := by
  have a := spin_action206 (n:=n) (M:=M) p
  have h := bare_action_neg (action_mul206 a a)
  have e (z : PacketPoint) : -(spin206 ν z.2*spin206 ν z.2)=
      ((bareFrequency ν (0,z.2)^2:ℝ):ℂ) • (1:Mat) := by
    ext i j
    cases i <;> cases j <;>
      simp [spin206,Matrix.mul_apply,sq]
  have v (A : G) : complexStiffness (-A)= -complexStiffness A := by
    ext; simp [complexStiffness]
  rw [v]
  simp only [e] at h
  exact h

def RealPoly211.board (P : RealPoly211) (A : G) :=
  P.eval (fun r => r • (1:G)) (-(A*A)) (shift211 false) (shift211 true)

include p in
theorem eval_action211 (P : RealPoly211) :
    BareGridAction 0 (complexStiffness (P.board ((bareSpin ν : G)ᵀ)))
      (fun z => (P.value (variables211 ν z.2):ℂ) • (1:Mat)) := by
  induction P with
  | const r => exact const_action211 r
  | energy => exact square_action211 p
  | first => exact shift_action211 false
  | second => exact shift_action211 true
  | add P Q a b =>
    simpa only [RealPoly211.board,RealPoly211.value,RealPoly211.eval,Complex.ofReal_add,
      add_smul] using add_action211 a b
  | mul P Q a b =>
    simpa only [RealPoly211.board,RealPoly211.value,RealPoly211.eval,Complex.ofReal_mul,
      Matrix.smul_mul,one_mul,smul_smul] using action_mul206 a b

def board211 (P Q : RealPoly211) (A : G) := P.board A + Q.board A*A

include p in
theorem board_action211 (P Q : RealPoly211) :
    BareGridAction 0 (complexStiffness (board211 P Q ((bareSpin ν : G)ᵀ)))
      (fun z => polySymbol211 ν P Q z.2) := by
  simpa only [polySymbol211,form211,Matrix.smul_mul,one_mul] using
    add_action211 (eval_action211 (n:=n) (M:=M) p P)
      (action_mul206 (eval_action211 p Q) (spin_action206 p))

include p in
/-- One real polynomial works on every bare periodic board, in the
Euclidean operator norm, with no dependence on the layer or frequency. -/
theorem periodic_approx211 {δ : ℝ} (h : 0<δ) :
    ∃ P Q : RealPoly211,∀ (n M : ℕ) [NeZero M],
      ‖D206 ν-board211 P Q ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ := by
  obtain ⟨P,Q,u⟩ := symbol_approx211 p (half_pos h)
  refine ⟨P,Q,fun n M _ => ?_⟩
  have d : BareGridAction 0 (complexStiffness (D206 (n:=n) (M:=M) ν))
      (fun z => diagonal206 ν z.2) := sampled_action205 _ (diagonal_real206 p)
  have a := action_sub206 d (board_action211 (n:=n) (M:=M) p P Q)
  exact (multiplier_norm205 (half_pos h).le _ (fun k => diagonal206 ν (gridPoint 0 k).2-
    polySymbol211 ν P Q (gridPoint 0 k).2) a (fun k => u _)).trans_eq (mul_div_cancel₀ _ two_ne_zero)

end
end SlabHeat3D.EulerSum
