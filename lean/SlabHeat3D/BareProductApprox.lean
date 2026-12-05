import SlabHeat3D.BareMatchedApprox
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "Poly₀" => SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → PacketPoint → ℂ

local notation "Line" => PacketPoint → Bool → ℂ
local notation "Lines" => SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → Line

def BareLineApprox (ν L : ℝ) (a : ℝ → Line) (b : Lines) :=
  ∀ i,BareApprox ν L (fun t x => a t x i) (fun D X Z x => b D X Z x i)

variable {ν L : ℝ} {p r y : ℝ → Line} {P R Y : Lines}

theorem bare_approx_link (a : BareLineApprox ν L p P) (b : BareLineApprox ν L r R) :
    BareApprox ν L (fun t => shiftLink (p t) (r t))
      (fun D X Z => shiftLink (P D X Z) (R D X Z)) := by
  unfold shiftLink
  simp only [Fintype.sum_bool]
  exact bare_approx_sum (bare_approx_mul (a true) (bare_approx_reverse (b true)))
    (bare_approx_mul (a false) (bare_approx_reverse (b false)))

theorem bare_approx_symmetric {h : Field₀} {H : Poly₀} (g : BareApprox ν L h H)
    (a : BareLineApprox ν L p P) (b : BareLineApprox ν L r R) (i j : Bool) :
    BareApprox ν L (fun t x => shiftSymmetric (h t) (p t) (r t) x i j)
      (fun D X Z x => shiftSymmetric (H D X Z) (P D X Z) (R D X Z) x i j) := by
  have q (v w) := bare_approx_mul (bare_approx_reverse (a v)) (bare_approx_mul g (b w))
  exact bare_approx_sum (q i j) (bare_approx_reverse (q j i))

theorem bare_approx_products (a : BareLineApprox ν L p P) (b : BareLineApprox ν L r R)
    (c : BareLineApprox ν L y Y) :
    BareMatrixApprox ν L (fun t => shiftProducts (p t) (r t) (y t))
      (fun D X Z => shiftProducts (P D X Z) (R D X Z) (Y D X Z)) := by
  intro i j
  have h := bare_approx_link a b
  have v := bare_approx_matched h (a true)
  have k (z : ℂ) := bare_approx_fixed (ν:=ν) (L:=L) (fun _ => z) continuous_const
  exact bare_approx_sum (bare_approx_sum
    (bare_approx_mul (k 18) (bare_approx_symmetric (bare_approx_matched v h) c b i j))
    (bare_approx_mul (k 36) (bare_approx_symmetric
      (bare_approx_matched v (bare_approx_link c b)) a b i j)))
    (bare_approx_mul (k 18) (bare_approx_symmetric
      (bare_approx_matched (bare_approx_matched h (c true)) h) a b i j))

end
end SlabHeat3D
