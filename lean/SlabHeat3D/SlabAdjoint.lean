import SlabHeat3D.ReversedKernel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
/-- Momentum reversal Θ in energy coordinates. It is complex linear. -/
def turnEnergy (x : E → ℂ) (i : E) := (momentumSign i:ℂ)*x i

/-- Adjoint of S for the complex energy inner product, in the original
coefficient kernel convention. -/
def slabAdjoint (t : ℝ) (y : E → ℂ) (a : E) :=
  ∑ i,y i*(coefficientEntry U t a i:ℂ)

theorem slab_adjoint_pair (t : ℝ) (x y : E → ℂ) :
    (∑ a,conj (x a)*slabAdjoint U t y a)=∑ i,conj (slabEvolution U t x i)*y i := by
  simp only [slabAdjoint,slabEvolution,map_sum,map_mul,Complex.conj_ofReal,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem turn_length (x : E → ℂ) : cLength (turnEnergy x)=cLength x := by
  unfold cLength cMass
  congr 1
  apply sum_congr rfl
  intro i _
  cases i <;> simp [turnEnergy,momentumSign]

omit [NeZero M] in
theorem turn_sub (x y : E → ℂ) : turnEnergy (x-y)=turnEnergy x-turnEnergy y := by
  funext i
  simp [turnEnergy,mul_sub]

omit [NeZero M] in
theorem turn_smul (c : ℂ) (x : E → ℂ) : turnEnergy (c • x)=c • turnEnergy x := by
  funext i
  simp only [turnEnergy,Pi.smul_apply,smul_eq_mul]
  ring

theorem slab_evolution_smul (t : ℝ) (c : ℂ) (x : E → ℂ) :
    slabEvolution U t (c • x)=c • slabEvolution U t x := by
  funext i
  simp only [slabEvolution,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem slab_adjoint_turn (hu : U.IsSymm) (t : ℝ) (x : E → ℂ) :
    slabAdjoint U t x=turnEnergy (slabEvolution U t (turnEnergy x)) := by
  funext i
  simp only [slabAdjoint,turnEnergy,slabEvolution,mul_sum]
  apply sum_congr rfl
  intro a _
  have h := congrArg Complex.ofReal (reversed_kernel U hu t i a)
  simp only [Complex.ofReal_mul] at h
  have sqr : (momentumSign i:ℂ)^2=1 := by cases i <;> simp [momentumSign]
  linear_combination (momentumSign i:ℂ)*x a*h - x a*(coefficientEntry U t i a:ℂ)*sqr

end
end SlabHeat3D
