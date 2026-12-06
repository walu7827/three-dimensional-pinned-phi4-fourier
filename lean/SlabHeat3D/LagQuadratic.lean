import SlabHeat3D.LagFrame
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

variable {ι : Type*}

def lagMatrix (V : VType) (t : ι → ℝ) (i : ι → I) : Matrix ι ι ℝ :=
  fun a b => lagCov V (t a-t b) (i a) (i b)

def lagForm (V : VType) (t : ι → ℝ) (i : ι → I) (x : ι → ℝ) (s : Finset ι) :=
  ∑ a ∈ s, ∑ b ∈ s, x a*(lagMatrix V t i a b*x b)

def lagVector (V : VType) (t : ι → ℝ) (i : ι → I) (x : ι → ℝ) (s : Finset ι) (u : ℝ) :=
  ∑ a ∈ s, x a • oneCoefficientFlow V (t a-u) (energyPositionRow V⁻¹ (i a))

theorem lag_vector_move (V : VType) (t : ι → ℝ) (i : ι → I) (x : ι → ℝ)
    (s : Finset ι) (u v : ℝ) :
    lagVector V t i x s u=oneCoefficientFlow V (v-u) (lagVector V t i x s v) := by
  unfold lagVector
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,←coefficient_add,show v-u+(t a-v)=t a-u by ring]

theorem lag_insert [DecidableEq ι] (V : VType) (t : ι → ℝ) (i : ι → I) (x : ι → ℝ)
    {a : ι} {s : Finset ι} (h : a ∉ s) (m : ∀ b ∈ s, t a≤t b) :
    lagForm V t i x (insert a s)-legMass (lagVector V t i x (insert a s) (t a))=
      lagForm V t i x s-legMass (lagVector V t i x s (t a)) := by
  let v := x a • energyPositionRow V⁻¹ (i a)
  let w := lagVector V t i x s (t a)
  have k : v ⬝ᵥ w=∑ b ∈ s, x a*(lagMatrix V t i a b*x b) := by
    unfold w lagVector
    rw [dotProduct_sum]
    apply sum_congr rfl
    intro b hb
    unfold v lagMatrix
    rw [lag_forward V (m b hb),smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_comm (x b)]
  have j : v ⬝ᵥ v=x a*(lagMatrix V t i a a*x a) := by
    unfold v lagMatrix
    rw [lag_forward V le_rfl,sub_self,oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have r : (∑ b ∈ s, x b*(lagMatrix V t i b a*x a))=v ⬝ᵥ w := by
    rw [k]
    apply sum_congr rfl
    intro b _
    unfold lagMatrix
    rw [lag_swap]
    ring
  have F : lagForm V t i x (insert a s)=v ⬝ᵥ v+v ⬝ᵥ w+(v ⬝ᵥ w+lagForm V t i x s) := by
    unfold lagForm
    simp only [sum_insert h,sum_add_distrib]
    rw [r,j,k]
  have A : lagVector V t i x (insert a s) (t a)=v+w := by
    unfold lagVector
    rw [sum_insert h,sub_self,oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply]
    rfl
  have mass (z : J → ℝ) : legMass z=z ⬝ᵥ z := by simp [legMass,dotProduct,pow_two]
  rw [F,A,mass,mass,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v]
  unfold w
  ring


end
end SlabHeat3D
