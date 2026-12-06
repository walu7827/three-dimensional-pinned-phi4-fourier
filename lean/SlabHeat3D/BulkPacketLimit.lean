import SlabHeat3D.ProjectedSymbolLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
variable {ν A H : ℝ} (hν : 0<ν) (x : ∀ n,InputBoard ν A H n (m n))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν
  (by norm_num : (0:ℝ)≤1) (InputBoard.he (x n)) (InputBoard.hs (x n)))
local notation "Q" => (fun n => packetHessianL2 (M:=m n) (wrappedWindow g n))
include hg hm

/-- First replacement after R13 (113), with the very same polynomials
as in R12. The time can be na, including a=0. -/
theorem transported_packet_limit (a : SymbolSpace) (T : ℕ → ScalarPolynomialData)
    (hT : Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a))
    {t : ℕ → ℝ} (ht : ∀ n,0≤t n) :
    Tendsto (fun j => limsup (fun n =>
      hsDistance (transportedHessian (U n) (Q n a) (t n))
        (transportedHessian (U n) (oddTranslation (T j)) (t n))) atTop) atTop (𝓝 0) := by
  apply packet_replacement_limit g hg hm a T hT _ (fun _ _ => Real.sqrt_nonneg _) zero_le_one
  intro j
  filter_upwards with n
  rw [one_mul]
  exact Real.sqrt_le_sqrt (transport_hs_difference hν (by norm_num : (0:ℝ)≤1)
    (InputBoard.he (x n)) (InputBoard.hs (x n)) _ _ (ht n))

/-- The replacement also holds in the integrated matrix of (111).
This leaves identification of the transported symbol in (113) open. -/
theorem bulk_packet_limit (a : SymbolSpace) (T : ℕ → ScalarPolynomialData)
    (hT : Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a))
    {B : ℝ} (hb : 0≤B) (ξ : ℕ → ℝ) :
    Tendsto (fun j => limsup (fun n =>
      hsDistance (bulkHessian (U n) (Q n a) B (ξ n))
        (bulkHessian (U n) (oddTranslation (T j)) B (ξ n))) atTop) atTop (𝓝 0) := by
  apply packet_replacement_limit g hg hm a T hT _ (fun _ _ => Real.sqrt_nonneg _) hb
  intro j
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have b := Real.sqrt_le_sqrt (bulk_hs_difference hν (by norm_num : (0:ℝ)≤1)
    (InputBoard.he (x n)) (InputBoard.hs (x n)) (Q n a) (oddTranslation (T j)) hn hb (ξ n))
  rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hb] at b
  exact b

end
end SlabHeat3D
