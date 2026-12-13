import SlabHeat3D.Crossing229Matrices
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

local notation "L" => Fin n × Face M
local notation "Rows" => Matrix (Site n M) (SlabCoord (Site n M)) ℂ
local notation "Sq" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ

def storeForm229 (V : Mat) (x y : J → ℂ) :=
  layer229 (pRow229 n M *ᵥ x) (pRow229 n M *ᵥ y)+
  (layer229 (qRow229 V⁻¹ *ᵥ x) (qRow229 V *ᵥ y)-
    bond229 (qRow229 V⁻¹ *ᵥ x) (qRow229 V⁻¹ *ᵥ y)/n)

def fluxForm229 (V : Mat) (x y : J → ℂ) :=
  bond229 (pRow229 n M *ᵥ x) (qRow229 V⁻¹ *ᵥ y)

theorem store_pair229 (V : Mat) (x y : J → ℂ) :
    cPair (storageMat229 V) x y=(storeForm229 V x y+storeForm229 V y x)/2 := by
  rw [storageMat229,pair_polar229]
  simp only [storeForm229,←pair_layer229,←pair_bond229,pair_matrix229,
    add_mulVec,sub_mulVec,smul_mulVec,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

theorem flux_pair229 (V : Mat) (x y : J → ℂ) :
    cPair (currentMat229 V) x y=fluxForm229 V x y+fluxForm229 V y x := by
  rw [currentMat229,pair_polar229]
  simp only [fluxForm229,←pair_bond229,pair_matrix229,smul_mulVec,dotProduct_smul,smul_eq_mul]
  ring

theorem p_row229 (x : J → ℂ) : pRow229 n M *ᵥ x=fun i => x (.inr i) := by
  funext i
  simp [pRow229,mulVec,dotProduct,ite_mul]

theorem q_real229 (V : Mat) (x : J → ℝ) :
    qRow229 V *ᵥ (fun i => (x i:ℂ))=fun i => ((V *ᵥ fun j => x (.inl j)) i:ℂ) := by
  funext i
  rw [←chart_entry_left]
  simp [qRow229,complexChart,mulVec,dotProduct]

theorem bond_real229 (p q : Field n M) :
    bond229 (fun i => (p i:ℂ)) (fun i => (q i:ℂ))=(flow229 q p:ℂ) := by
  simp only [bond229,plus229,jump229,dotProduct,Fintype.sum_prod_type,flow229,sectionCurrent]
  push_cast
  simp only [mul_sum,mul_assoc]

theorem layer_real229 (p q : Field n M) :
    layer229 (fun i => (p i:ℂ)) (fun i => (q i:ℂ))=
      (((fun i : I => weight229 i.1*p i) ⬝ᵥ q:ℝ):ℂ) := by
  simp [layer229,dotProduct]

theorem flow_read229 (V : Mat) : reads229 V (currentMat229 V) flow229 := by
  intro x
  rw [flux_pair229,←two_mul]
  simp only [fluxForm229,p_row229,q_real229,bond_real229]
  rfl

end
end SlabHeat3D
