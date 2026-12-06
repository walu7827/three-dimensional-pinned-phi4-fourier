import SlabHeat3D.Local203Point
import SlabHeat3D.Harm219Equation
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

/-- R23 (202) applied at each selected leg, with the adjoint on that
leg. The auxiliary frequency in tensorEstimate201 is zero because
(219) already bounds the harmonic action itself. -/
theorem adjoint_point218 {b T t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (x : X) (hx : tensorEstimate201 W 0 x b) :
    layerSize (action197 W t true x-slots203 x (returnMatrix203 W t))≤
      ((k+1:ℕ):ℝ)*(‖kernel197 W t true‖*(error202 n 0 T*b)) := by
  let D := kernel197 W t true
  have eq (h : Fin (k+1)) : leg197 W t true h x-leg194 (returnMatrix203 W t) h x=
      leg194 D h (rest202 W t h x-leg194 (propMatrix192 W t)ᵀ h x) := by
    rw [factor197_202,returnMatrix203,compose203,leg_sub202]
  change layerSize ((∑ h,leg197 W t true h) x-∑ h,leg194 (returnMatrix203 W t) h x)≤_
  rw [LinearMap.sum_apply,←sum_sub_distrib]
  simp_rw [eq]
  refine (sum_size198 _).trans ((sum_le_sum (fun h _ =>
    (leg_size202 D h _).trans (mul_le_mul_of_nonneg_left
      (short202 p a s ht h x hx) (norm_nonneg D)))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem adjoint_tail218 {b t C : ℝ} (ht : 0≤t) (x : X) (hx : layerSize x≤b)
    (d : ‖kernel197 W t true‖≤C*markDecay t) :
    layerSize (slots203 x (returnMatrix203 W t))≤((k+1:ℕ):ℝ)*(C*b)*markDecay t := by
  have h : ‖returnMatrix203 W t‖≤C*markDecay t :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((transpose_norm192 _).le.trans (prop_norm202 p a s ht))).trans d)
  refine (slots_size219 _ x).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul h hx (layer_size_nonneg x) ((norm_nonneg _).trans h)) (Nat.cast_nonneg _)).trans_eq ?_)
  ring

end
end SlabHeat3D.EulerSum
