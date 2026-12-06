import SlabHeat3D.ChartAction
import SlabHeat3D.ProductDistance
import SlabHeat3D.PhysicalQuantizedBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs
local notation "Mat" => Matrix J J ℂ

/-- The common matrix before momentum readout and the right sign in (52). -/
def chartProduct (W : Matrix I I ℝ) (L : Mat) : Mat :=
  complexChart W*L*complexChart W

/-- Change the two charts separately around the actual signed kernel.
Then (51) can be applied between two bare periodic multipliers. -/
theorem face_product_distance (ξ : ℝ) (P : Mat) :
    hsDistance (chartProduct U (faceHessian U ξ)) (chartProduct (bareRoot ν n M) P)≤
      forwardCost ν 1*hsDistance (complexChart U) (complexChart (bareRoot ν n M))+
      forwardCost ν 1^2*hsDistance (faceHessian U ξ) P := by
  let D := complexChart U
  let B := complexChart (bareRoot ν n M)
  let L : Mat := faceHessian U ξ
  let C := forwardCost ν 1
  have cp : 0≤C := zero_le_one.trans (forward_cost_one oneSpring)
  have dp : Dᵀ=D := chart_transpose (physical_energy_root_posDef hν oneSpring he hs)
  have bp : Bᵀ=B := chart_transpose (bare_root_positive hν)
  have bd (z) : cLength (B *ᵥ z)≤C*cLength z := bare_chart_action hν z
  have dd (z) : cLength (Dᵀ *ᵥ z)≤C*cLength z := by
    rw [dp]
    exact hartree_chart_action hν he hs z
  have bt (z) : cLength (Bᵀ *ᵥ z)≤C*cLength z := by rw [bp]; exact bd z
  have l : PairBound L (1/2) := face_hessian_bound hν oneSpring he hs ξ
  have lp : (0:ℝ)≤1/2 := by norm_num
  have a : hsDistance (D*L*D) (B*L*D)≤C*((1/2)*hsDistance D B) :=
    (hs_distance_right D _ _ cp dd).trans (mul_le_mul_of_nonneg_left
      (hs_distance_right L D B lp (packet_action_bound (pair_transpose l))) cp)
  have b : hsDistance (B*L*D) (B*L*B)≤C*((1/2)*hsDistance D B) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact (hs_distance_left B _ _ cp bd).trans (mul_le_mul_of_nonneg_left
      (hs_distance_left L D B lp (packet_action_bound l)) cp)
  have c : hsDistance (B*L*B) (B*P*B)≤C*(C*hsDistance L P) :=
    (hs_distance_right B _ _ cp bt).trans (mul_le_mul_of_nonneg_left
      (hs_distance_left B L P cp bd) cp)
  change hsDistance (D*L*D) (B*P*B)≤C*hsDistance D B+C^2*hsDistance L P
  refine (hs_distance_triangle _ (B*L*B) _).trans ?_
  refine (add_le_add ((hs_distance_triangle _ (B*L*D) _).trans (add_le_add a b)) c).trans_eq ?_
  ring

theorem chart_product_action (W : Matrix I I ℝ) (L : Mat) {C G : ℝ}
    (cp : 0≤C) (gp : 0≤G)
    (d : ∀ z,cLength (complexChart W *ᵥ z)≤C*cLength z)
    (l : ∀ z,cLength (L *ᵥ z)≤G*cLength z) (z : J → ℂ) :
    cLength (chartProduct W L *ᵥ z)≤(C*G*C)*cLength z := by
  rw [chartProduct,←mulVec_mulVec,←mulVec_mulVec,mul_assoc C G,mul_assoc,mul_assoc G]
  exact (d _).trans (mul_le_mul_of_nonneg_left
    ((l _).trans (mul_le_mul_of_nonneg_left (d _) gp)) cp)

end
end SlabHeat3D
