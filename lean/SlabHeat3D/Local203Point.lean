import SlabHeat3D.Local203Matrix
import SlabHeat3D.Local203Clock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots J (k+1)
local notation "P" => propMatrix192

private theorem weighted203 {η b R t : ℝ} (hr : 0<R) (ht : 0≤t)
    (h : Fin (k+1)) (x : X) (hx : tensorEstimate201 U η x b) :
    layerSize (clock203 R (η/n) t • rest202 U t h x-leg194 (P U t)ᵀ h x)≤cost203 n R η t*b := by
  let w := clock203 R (η/n) t
  let y := rest202 U t h x
  let z := leg194 (P U t)ᵀ h x
  have bp := (layer_size_nonneg x).trans hx.1
  have wp : ‖w‖≤1 := clock_bound203 hr ht _
  have yp : layerSize y≤b :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (rest_mass202 p a s ht h x))
      (Real.sqrt_nonneg _)).trans hx.1
  have zp : layerSize z≤b :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (leg_contract202 ((transpose_norm192 _).le.trans (prop_norm202 p a s ht)) h x))
      (Real.sqrt_nonneg _)).trans hx.1
  change layerSize (w • y-z)≤min 2 (error202 n η t+‖w-1‖)*b
  rw [min_mul_of_nonneg _ _ bp]
  apply le_min
  · refine (sub201 _ _).trans ?_
    rw [smul_layer_size,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (layer_size_nonneg _) wp).trans yp) zp
  · rw [show w • y-z=y-z+(w-1) • y by rw [sub_smul,one_smul]; abel,add_mul]
    refine (add_size202 _ _).trans (add_le_add (short202 p a s ⟨ht,le_rfl⟩ h x hx) ?_)
    rw [smul_layer_size]
    exact mul_le_mul_of_nonneg_left yp (norm_nonneg _)

/-- Compare the entire sum in (197) with the matrix integrand in
(203). The bound still applies beyond the next layer's shorter window. -/
theorem point203 {η b R t : ℝ} (hr : 0<R) (ht : 0≤t)
    (x : X) (hx : tensorEstimate201 U η x b) :
    layerSize (clock203 R (η/n) t • action197 U t true x-slots203 x (returnMatrix203 U t))≤
      ((k+1:ℕ):ℝ)*b*(‖kernel197 U t true‖*cost203 n R η t) := by
  let w := clock203 R (η/n) t
  let D := kernel197 U t true
  have eq (h : Fin (k+1)) : w • leg197 U t true h x-leg194 (returnMatrix203 U t) h x=
      leg194 D h (w • rest202 U t h x-leg194 (P U t)ᵀ h x) := by
    rw [factor197_202,returnMatrix203,compose203,leg_sub202]
    congr 1
    funext v
    simp only [leg194,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm w,D]
  change layerSize (w • (∑ h,leg197 U t true h) x-∑ h,leg194 (returnMatrix203 U t) h x)≤_
  rw [LinearMap.sum_apply,smul_sum,←sum_sub_distrib]
  simp_rw [eq]
  refine (sum_size198 _).trans ((sum_le_sum (fun h _ =>
    (leg_size202 D h _).trans (mul_le_mul_of_nonneg_left
      (weighted203 p a s hr ht h x hx) (norm_nonneg D)))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold D
  ring

end
end SlabHeat3D.EulerSum
