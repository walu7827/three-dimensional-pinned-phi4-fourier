import SlabHeat3D.Triple218Freeze
import SlabHeat3D.PositionReadBound
import SlabHeat3D.Layer191Size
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
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing
local notation "Z" => ((0,0,0) : RelativeStep)

/-- Uniform bound at the return end of (216), before the short-time
matrix replacement. The common site restricts two chart rows. -/
private theorem pair_end218 (e : MarkLayout (k+3) (k+1)) (y : Y) :
    size193 (rows193 n M Z) W 0 e (fun _ => false) y≤(1+1/ν)^2*layerSize y := by
  rw [size193,layerSize,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold cLength
  rw [←Real.sqrt_sq (show 0≤(1+1/ν)^2 by positivity),←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [Fintype.sum_prod_type,sum_marks e (fun t => ‖y t‖^2),sum_comm
    (s:=univ (α:=Fin 2 → J)),mul_sum]
  apply sum_le_sum; intro v _
  have eq (i : I) : read193 (rows193 n M Z) W 0 e (fun _ => false) y (v,i)=
      ∑ b,(tensorEntry (chartEntry W⁻¹) (doubleSite n M i) b:ℂ)*y (putMarks e b v) := by
    simp [read193,readWeight193,reading_row_zero,siteReadingRow,tensorEntry,
      Fin.prod_univ_two,doubleSite,rows193,wrapStep,
      show ((0:Fin (n+1)),(0:ZMod M),(0:ZMod M))=(0:I) from rfl]
  simp_rw [eq]
  exact gram_restrict_bound _
    (tensor_array_bound _ (inverse_chart_bound (n:=n) (M:=M) p zero_le_one a s) 2)
    (doubleSite n M) (Function.Embedding.refl _) (fun b => y (putMarks e b v))

def endCost218 (ν : ℝ) (k : ℕ) := ‖(k:ℂ)+1‖*(readingScale ν^2*(1+1/ν)^2)

theorem end_nonneg218 (ν : ℝ) (k : ℕ) : 0≤endCost218 ν k := by
  unfold endCost218
  positivity

theorem end_size218 (y : Y) :
    layerSize (newReturn218 W k y)≤endCost218 ν k*layerSize y := by
  let σ := Equiv.refl (Fin (k+3))
  change layerSize (((k:ℂ)+1) • symSlots (send197 W true (triple197 W σ y)))≤_
  rw [smul_layer_size,endCost218,mul_assoc ‖_‖,mul_assoc (readingScale ν^2)]
  exact mul_le_mul_of_nonneg_left ((sym_layer_size _).trans
    ((third_bound197 p a s true σ y).trans (mul_le_mul_of_nonneg_left
      (pair_end218 p a s _ y) (sq_nonneg _)))) (norm_nonneg _)

theorem start_size218 (x : X) :
    layerSize (rawRise W⁻¹ x)≤Real.sqrt ((1/ν^2)^3)*layerSize x := by
  have h := rise191_size p a s x 0
  have eq : rise191 W x 0=(-1:ℂ) • rawRise W⁻¹ x := by
    simp [rise191,slotPerm]
    rfl
  rwa [eq,smul_layer_size,norm_neg,norm_one,one_mul] at h

end
end SlabHeat3D.EulerSum
