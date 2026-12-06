import SlabHeat3D.Slice194Projection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "D" => (L+1+1:ℕ)
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Sm" => ε*Real.exp (2*gradeExponent ν 1*((((L+1+1):ℕ):ℝ)+1)^4)≤1/10
local notation "A" => energyAppellTensor U γ
open Fin.CommRing

/-- Projection of a slice, before multiplying by the degree. -/
def lowSlice194 (K : Z) (i : J) :=
  A (headSlices K i)-O (headSlices K i)

/-- Derivative of the projection of the original tensor. -/
def lowDerivative194 (K : Z) (i : J) := energyPartial U⁻¹ i (A K-O K)

local notation "Pr" => lowSlice194 p a s
local notation "Er" => lowDerivative194 p a s

theorem derivative194 {K : Z} (hk : ∀ σ t,K (slotPerm σ t)=K t) (i : J) :
    Er K i=fun x => (D:ℂ)*A (headSlices K i) x-energyPartial U⁻¹ i (O K) x := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  funext x
  have u := (energy_tensor_growth U γ K).1.differentiable (by simp) x
  have v := (grade_growth (physical_grade_spec p zero_le_one a U K)).1.differentiable (by simp) x
  unfold lowDerivative194 headSlices
  rw [←energy_tensor_gradient p zero_le_one a s γ K hk]
  unfold energyPartial
  rw [fderiv_sub u v,ContinuousLinearMap.sub_apply]

theorem low_poly194 (K : Z) (i : J) : Pr K i ∈ phasePolys n M L :=
  (appell_low_pair p zero_le_one a s
    (physical_grade_spec p zero_le_one a U (headSlices K i)) (phasePolys n M L).zero_mem).1

theorem derivative_poly194 (sm : Sm) {K : Z} (hk : ∀ σ t,K (slotPerm σ t)=K t) (i : J) :
    Er K i ∈ phasePolys n M L := by
  rw [derivative194 p a s hk]
  exact ((grade_gradient_error p zero_le_one a s (le_refl D)
    (grade_cost_le_twice ν 1) sm K hk (physical_grade_spec p zero_le_one a U K)).1 i).1

end
end SlabHeat3D.EulerSum
