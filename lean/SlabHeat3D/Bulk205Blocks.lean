import SlabHeat3D.Bulk205Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "V" => bareRoot ν n M

include p in
theorem periodic_blocks205 (t : ℝ) :
    (periodicKernel205 ν t false : G)=up204 (V⁻¹*cube205 ν t) ∧
    (periodicKernel205 ν t true : G)=mom204 (cube205 ν t) := by
  let F : Bool → Matrix I J ℝ := siteReadingRow V⁻¹
  have u : F false=V⁻¹*pick205 false := (rows205 (V)⁻¹).1
  have v : F true=pick205 true := (rows205 (V)⁻¹).2
  constructor
  · change (F false)ᵀ*cube205 ν t*F true=_
    rw [u,v,transpose_mul,(bare_inverse_id p).2.2,Matrix.mul_assoc (pick205 false)ᵀ,
      (blocks205 _).1]
  · change (F true)ᵀ*cube205 ν t*F true=_
    rw [v]
    ext i j
    cases i <;> cases j <;>
      simp [pick205,mom204,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

private theorem up_grid205 (A : Mat) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (up204 A) *ᵥ v) k i=
      if i then 0 else gridTransform (complexStiffness A *ᵥ (fun j => v (.inr j))) k := by
  cases i <;> simp [gridPair,gridTransform,energyIndex,complexStiffness,up204,mulVec,dotProduct,Fintype.sum_sum_type]

private theorem mom_grid205 (A : Mat) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (mom204 A) *ᵥ v) k i=
      if i then gridTransform (complexStiffness A *ᵥ (fun j => v (.inr j))) k else 0 := by
  cases i <;> simp [gridPair,gridTransform,energyIndex,complexStiffness,mom204,mulVec,dotProduct,Fintype.sum_sum_type]

include p in
theorem static_grid205 (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (periodicKernel205 ν 0 false) *ᵥ v) k i=
      if i then 0 else (bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*
        (gridCube205 ν 0 k*gridPair v k true) := by
  have inv (w : I → ℂ) : gridTransform (complexStiffness V⁻¹ *ᵥ w) k=
      (bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*gridTransform w k := by
    change slabChar k ⬝ᵥ (complexStiffness V⁻¹ *ᵥ w)=_*(slabChar k ⬝ᵥ w)
    rw [dotProduct_mulVec,←mulVec_transpose,
      show (complexStiffness V⁻¹)ᵀ=complexStiffness V⁻¹ from congrArg complexStiffness (bare_inverse_id p).2.2,
      bare_inverse_character p,smul_dotProduct,smul_eq_mul]
  rw [(periodic_blocks205 p _).1,up_grid205,
    show complexStiffness (V⁻¹*cube205 ν 0)=complexStiffness V⁻¹*complexStiffness (cube205 ν 0)
      from Matrix.map_mul (f:=Complex.ofRealHom),←mulVec_mulVec,inv,grid_cube205 p]
  rfl

include p in
theorem return_grid205 (t : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (periodicReturn205 ν t) *ᵥ v) k i=
      if i then gridCube205 ν t k*(∑ j,bareFlowSymbol ν t (gridPoint 0 k) true j*gridPair v k j)
      else 0 := by
  rw [periodicReturn205,(periodic_blocks205 p _).2,short_complex_mul,←mulVec_mulVec,
    mom_grid205,grid_cube205 p,←bare_action_flow p 0 t v k true]
  rfl

end
end SlabHeat3D.EulerSum
