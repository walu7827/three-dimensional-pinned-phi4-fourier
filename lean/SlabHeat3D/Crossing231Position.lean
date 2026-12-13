import SlabHeat3D.Crossing229Forms
import SlabHeat3D.FrameImageEnergy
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

theorem q_action231 (V : Mat) (x : J → ℂ) :
    qRow229 V *ᵥ x=complexStiffness V *ᵥ (fun i => x (.inl i)) := by
  funext i
  simp [qRow229,mulVec,dotProduct,complexChart,Fintype.sum_sum_type,chartEntry,complexStiffness]

theorem q_flight231 (V : Mat) (u : V⁻¹*V=1) (P : FlightData n) (p : Face M) :
    qRow229 V⁻¹ *ᵥ flightEnergy V P p 0 0=siteFlight P p 0 0 0 := by
  have e : complexStiffness V⁻¹*complexStiffness V=1 := by
    change Complex.ofRealHom.mapMatrix V⁻¹*Complex.ofRealHom.mapMatrix V=1
    rw [←map_mul,u,map_one]
  rw [q_action231]
  simp only [flightEnergy,Sum.elim_inl,mulVec_mulVec,e,one_mulVec]

theorem inverse_pair231 (V : Mat) (u : V⁻¹*V=1) (v : V⁻¹ᵀ=V⁻¹) (x y : J → ℂ) :
    (qRow229 V⁻¹ *ᵥ x) ⬝ᵥ (qRow229 V *ᵥ y)=
      (fun i : I => x (.inl i)) ⬝ᵥ (fun i => y (.inl i)) := by
  have e : (complexStiffness V⁻¹)ᵀ*complexStiffness V=1 := by
    change Complex.ofRealHom.mapMatrix (V⁻¹ᵀ)*Complex.ofRealHom.mapMatrix V=1
    rw [←map_mul,v,u,map_one]
  rw [q_action231,q_action231,←vecMul_transpose,←dotProduct_mulVec,mulVec_mulVec,e,one_mulVec]

end
end SlabHeat3D
