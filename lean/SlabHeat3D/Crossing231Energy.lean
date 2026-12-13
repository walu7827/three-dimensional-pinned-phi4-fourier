import SlabHeat3D.Crossing231Freeze
import SlabHeat3D.Crossing231Error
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

open PacketTopology
open scoped ComplexConjugate

theorem layer_error231 (X : ℝ) (x y : I → ℂ) :
    layer229 x y=osc231 X x ⬝ᵥ y+((1/2-X:ℝ):ℂ)*(x ⬝ᵥ y) := by
  simp only [dotProduct,layer229,osc231,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem store_diag231 (V : Mat) (x : J → ℂ) :
    cPair (storageMat229 V) x (fun j => conj (x j))=
      ((storeForm229 V x (fun j => conj (x j))).re:ℂ) := by
  rw [store_pair229,Complex.re_eq_add_conj]
  simp only [storeForm229,p_row229]
  simp [layer229,bond229,plus229,jump229,qRow229,
    complexChart,mulVec,dotProduct,map_ofNat]

theorem flux_diag231 (V : Mat) (x : J → ℂ) :
    cPair (currentMat229 V) x (fun j => conj (x j))=
      2*((fluxForm229 V (fun j => conj (x j)) x).re:ℂ) := by
  rw [flux_pair229,Complex.re_eq_add_conj]
  simp only [fluxForm229,p_row229]
  simp [bond229,plus229,jump229,qRow229,
    complexChart,mulVec,dotProduct,map_ofNat]
  ring

theorem energy_unit231 (V : Mat) (u : V⁻¹*V=1) (v : V⁻¹ᵀ=V⁻¹)
    (x : J → ℂ) (hx : cMass x=1) :
    (pRow229 n M *ᵥ x) ⬝ᵥ (pRow229 n M *ᵥ (fun i => conj (x i)))+
    (qRow229 V⁻¹ *ᵥ x) ⬝ᵥ (qRow229 V *ᵥ (fun i => conj (x i)))=1 := by
  rw [inverse_pair231 _ u v,p_row229,p_row229,add_comm]
  have e := congrArg Complex.ofReal hx
  simp only [cMass,Fintype.sum_sum_type,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_one] at e
  simpa only [dotProduct,Complex.mul_conj'] using e

end
end SlabHeat3D
