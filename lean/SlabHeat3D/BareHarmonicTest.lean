import SlabHeat3D.BareSpinSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

variable {ν : ℝ}

private theorem spin_cancel (hν : 0<ν) (h : PacketPoint → ℂ) (X : ℝ) (z : J → ℝ) :
    (∑ a,∑ b,bareBranchBoard h X a b*
      ((z a:ℂ)*(bareSpin ν *ᵥ z) b))=0 := by
  let H := fun a b : J => ∑ l,bareBranchBoard h X a l*(bareSpin ν l b:ℂ)
  have e : (∑ a,∑ b,bareBranchBoard h X a b*((z a:ℂ)*(bareSpin ν *ᵥ z) b))=
      ∑ a,∑ b,H a b*((z a:ℂ)*z b) := by
    apply sum_congr rfl
    intro a _
    simp only [H,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
  rw [e]
  apply neg_eq_self.mp
  conv_lhs => rw [sum_comm,←sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  unfold H
  rw [bare_spin_pair_skew hν h X b a]
  ring

/-- R9 (78), the L₀Q_h term vanishes on the original undamped orbit.
The Wick subtraction is time independent. -/
theorem bare_test_deriv (hν : 0<ν) (h : PacketPoint → ℂ) (X : ℝ) (x : Phase n M) (t : ℝ) :
    HasDerivAt (fun s => bareQuadratic ν h X (bareState ν s x)) 0 t := by
  let z := energyChart (bareRoot ν n M) x
  let v := fun s => bareRotation ν s *ᵥ z
  let w := bareSpin ν *ᵥ v t
  have d (a) : HasDerivAt (fun s => (v s a:ℂ)) (w a:ℂ) t :=
    (hasDerivAt_pi.mp (bare_rotation_deriv hν z t) a).ofReal_comp
  have r := spin_cancel hν h X (v t)
  have l : (∑ a,∑ b,bareBranchBoard h X a b*((w a:ℂ)*v t b))=0 := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_) r
    rw [bare_branch_symmetric h X b a,mul_comm (w b:ℂ)]
  simp only [bareQuadratic,bare_rotation_chart hν,wickTwo]
  have u := (HasDerivAt.fun_sum (u:=univ) fun a _ =>
    HasDerivAt.fun_sum (u:=univ) fun b _ =>
      ((((d a).mul (d b)).sub_const (if a=b then (1:ℂ) else 0)).const_mul
        (bareBranchBoard h X a b))).const_mul (1/2:ℂ)
  apply u.congr_deriv
  simp only [mul_add,sum_add_distrib,l,show (∑ a,∑ b,bareBranchBoard h X a b*
    ((v t a:ℂ)*w b))=0 from r,add_zero,mul_zero]

theorem bare_test_invariant (hν : 0<ν) (h : PacketPoint → ℂ) (X : ℝ)
    (x : Phase n M) (t : ℝ) :
    bareQuadratic ν h X (bareState ν t x)=bareQuadratic ν h X x := by
  have d := bare_test_deriv hν h X x
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  rw [e]
  simp only [bareQuadratic,bare_rotation_chart hν,bare_rotation_zero hν,one_mulVec]

end
end SlabHeat3D
