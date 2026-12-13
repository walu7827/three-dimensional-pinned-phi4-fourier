import SlabHeat3D.Crossing229Trace
import SlabHeat3D.ChartAction
import SlabHeat3D.TwoLegBound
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

def pRow229 (n M : ℕ) [NeZero M] : Matrix (Site n M) (SlabCoord (Site n M)) ℂ := fun i j => if j=Sum.inr i then 1 else 0
def qRow229 (V : Mat) : Rows := fun i j => complexChart V (.inl i) j

def plus229 (p : I → ℂ) (b : L) := p (b.1.castSucc,b.2)+p (b.1.succ,b.2)
def jump229 (q : I → ℂ) (b : L) := q (b.1.succ,b.2)-q (b.1.castSucc,b.2)
def bond229 (p q : I → ℂ) := (-1/2:ℂ)*(plus229 p ⬝ᵥ jump229 q)
def layer229 (p q : I → ℂ) := (fun i : I => (weight229 i.1:ℂ)*p i) ⬝ᵥ q

def bondMat229 (P Q : Rows) : Sq :=
  (-1/2:ℂ) • (Matrix.transpose (fun b : L => fun j => plus229 (fun i => P i j) b) *
    Matrix.of (fun b : L => fun j => jump229 (fun i => Q i j) b))
def layerMat229 (P Q : Rows) : Sq :=
  Matrix.transpose (fun i : I => fun j => (weight229 i.1:ℂ)*P i j) * Q

def polarMat229 (A : Sq) := (1/2:ℂ) • (A+Aᵀ)
def currentMat229 (V : Mat) := polarMat229 ((2:ℂ) • bondMat229 (pRow229 n M) (qRow229 V⁻¹))
/-- Expansion of the endpoint average in work229. The second term in
the potential keeps the entire 1/n difference of the two layer weights. -/
def storageMat229 (V : Mat) := polarMat229 (layerMat229 (pRow229 n M) (pRow229 n M)+
  (layerMat229 (qRow229 V⁻¹) (qRow229 V) - (n:ℂ)⁻¹ • bondMat229 (qRow229 V⁻¹) (qRow229 V⁻¹)))

theorem pair_matrix229 (A : Sq) (x y : J → ℂ) : cPair A x y=x ⬝ᵥ (A *ᵥ y) := by
  simp only [cPair,dotProduct,mulVec,mul_sum,mul_assoc]

theorem pair_polar229 (A : Sq) (x y : J → ℂ) :
    cPair (polarMat229 A) x y=(cPair A x y+cPair A y x)/2 := by
  simp only [polarMat229,pair_matrix229,smul_mulVec,add_mulVec,dotProduct_smul,
    dotProduct_add,smul_eq_mul,mulVec_transpose]
  rw [dotProduct_comm x (y ᵥ* A),←dotProduct_mulVec]
  ring

theorem pair_bond229 (P Q : Rows) (x y : J → ℂ) :
    cPair (bondMat229 P Q) x y=bond229 (P *ᵥ x) (Q *ᵥ y) := by
  rw [pair_matrix229,bondMat229,smul_mulVec,dotProduct_smul,←mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  simp only [Matrix.of_apply,bond229,plus229,jump229,mulVec,dotProduct,smul_eq_mul,add_mul,
    sub_mul,sum_add_distrib,sum_sub_distrib]

theorem pair_layer229 (P Q : Rows) (x y : J → ℂ) :
    cPair (layerMat229 P Q) x y=layer229 (P *ᵥ x) (Q *ᵥ y) := by
  rw [pair_matrix229,layerMat229,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [layer229,mulVec,dotProduct,mul_sum,mul_assoc]

end
end SlabHeat3D
