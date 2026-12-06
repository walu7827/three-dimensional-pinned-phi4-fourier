import SlabHeat3D.ReturnSchur
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y : Type*} [Fintype X] [Fintype Y]

def returnSandwich (H : X → X → ℂ) (P R : X → Y → ℂ) (a b : Y) :=
  cPair H (fun i => P i a) (fun l => R l b)

def returnSymmetric (H : X → X → ℂ) (P R : X → Y → ℂ) (a b : Y) :=
  returnSandwich H P R a b+returnSandwich H P R b a

theorem return_pair_add {A B : X → X → ℂ} {K L : ℝ} (a : PairBound A K) (b : PairBound B L) :
    PairBound (fun i j => A i j+B i j) (K+L) := by
  intro x y
  simp only [cPair,mul_add,add_mul,sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (a x y) (b x y))

theorem return_sandwich_bound {H : X → X → ℂ} {P R : X → Y → ℂ} {D K L : ℝ}
    (p : 0≤D) (h : PairBound H D) (a : ReturnFrame P K) (b : ReturnFrame R L) :
    PairBound (returnSandwich H P R) (D*K*L) := by
  intro x y
  unfold cPair returnSandwich
  rw [←pair_expand H x y (fun j i => P i j) (fun j i => R i j)]
  have q := (coeff_nonneg _).trans (a x)
  exact ((h _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a x) p) (b y)
    (coeff_nonneg _) (mul_nonneg p q))).trans_eq (by ring)

/-- Apply the Schur estimate before reattaching the two free rows. -/
theorem return_symmetric_bound {H A B : X → X → ℂ} {P R : X → Y → ℂ} {D K L U V : ℝ}
    (p : 0≤D) (q : 0≤K) (s : 0≤L) (h : ∀ i j,‖H i j‖≤D)
    (a : ReturnFrame A K) (b : ReturnFrame B L) (u : ReturnFrame P U) (v : ReturnFrame R V) :
    PairBound (returnSymmetric (fun i j => H i j*A i j*B i j) P R)
      (2*(D*(K*L)*U*V)) := by
  have w := return_sandwich_bound (by positivity : 0≤D*(K*L)) (return_three_bound p q s h a b) u v
  rw [two_mul]
  exact return_pair_add w (pair_transpose w)

end
end SlabHeat3D
