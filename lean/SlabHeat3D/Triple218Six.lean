import SlabHeat3D.Triple218Old
import SlabHeat3D.Return197Factor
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
local notation "Mat" => Matrix I I ℝ
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

/-- The all-new return before the factor -6ε. The incoming degree
counts all possible differentiated slots of the symmetric input. -/
def newReturn218 (B : Mat) (d : ℕ) :
    ComplexSlots J (d+3) →L[ℝ] ComplexSlots J (d+1) :=
  ((((d:ℂ)+1) • return197 B true (Equiv.refl _)).toContinuousLinearMap).restrictScalars ℝ

def tripleCost218 (ν : ℝ) (k : ℕ) :=
  ‖-((k:ℂ)+1)*mult197 k‖*oldCost218 ν k

theorem tripleCost_nonneg218 (ν : ℝ) (k : ℕ) : 0≤tripleCost218 ν k :=
  mul_nonneg (norm_nonneg _) (oldCost_nonneg218 ν k)

private theorem signed218 (B : Mat) (ε : ℝ) (y : Y) :
    down218 B k (ε • ((-((k:ℂ)+1)) • symSlots y))+
        (6*ε) • newReturn218 B k y=
      ε • ((-((k:ℂ)+1)*mult197 k) •
        (return197 B true (Equiv.refl _) (symSlots y)-kept197 B true (fun _ : Unit => y))) := by
  have eq := kept_six197 B true (fun _ : Unit => y)
  simp only [Fintype.sum_unique] at eq
  rw [map_smul,mul_comm (6:ℝ),←smul_smul,←smul_add]
  congr 1
  change mult197 k • return197 B true (Equiv.refl _) (-((k:ℂ)+1) • symSlots y)+
    (6:ℝ) • (((k:ℂ)+1) • return197 B true (Equiv.refl _) y)=_
  rw [map_smul,←Complex.coe_smul,Complex.ofReal_ofNat,smul_comm (6:ℂ),←eq,
    ←smul_smul,smul_sub,smul_comm (mult197 k),neg_smul,neg_smul,smul_sub]
  abel

/-- R24 (218), before replacing the full propagator and the delayed
input. R22 (197) counts the new triples exactly. -/
theorem triple_bound218 {δ : ℝ} (y : Y)
    (q : ∀ e : MarkLayout (k+3) (k+1),(∃ j : Fin 2,3≤(e (.inl j)).val) →
      ∀ σ c,size193 σ W 0 e c y≤δ) :
    layerSize (down218 W k (ε • ((-((k:ℂ)+1)) • symSlots y))+
      (6*ε) • newReturn218 W k y)≤ε*(tripleCost218 ν k*δ) := by
  rw [signed218,←Complex.coe_smul,smul_layer_size,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg a,smul_layer_size,tripleCost218,mul_assoc ‖_‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (old_triple218 p a s y q) (norm_nonneg _)) a

end
end SlabHeat3D.EulerSum
