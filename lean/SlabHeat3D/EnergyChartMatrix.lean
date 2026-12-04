import SlabHeat3D.ForwardEnergyRoot
import SlabHeat3D.TensorArrayBound
import SlabHeat3D.EnergySlots
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}

open Matrix

def chartEntry (B : Matrix I I ℝ) : J → J → ℝ
  | .inl i,.inl j => B i j
  | .inr i,.inr j => if i=j then 1 else 0
  | _,_ => 0

theorem chart_entry_left (B : Matrix I I ℝ) (y : J → ℝ) (i : I) :
    (∑ j,chartEntry B (.inl i) j*y j)=(B *ᵥ (fun j => y (.inl j))) i := by
  simp [Fintype.sum_sum_type,chartEntry,mulVec,dotProduct]

theorem chart_entry_right (B : Matrix I I ℝ) (y : J → ℝ) (i : I) :
    (∑ j,chartEntry B (.inr i) j*y j)=y (.inr i) := by
  simp [Fintype.sum_sum_type,chartEntry,ite_mul]

theorem energy_chart_sum (B : Matrix I I ℝ) (x : Phase n M) (i : J) :
    energyChart B x i=∑ j,chartEntry B i j*energyChart 1 x j := by
  cases i with
  | inl i => rw [chart_entry_left]; simp [energyChart]
  | inr i => rw [chart_entry_right]; rfl

theorem physical_chart_bound : ArrayOperatorBound (chartEntry U) (forwardCost ν g) := by
  intro y
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (f:=fun j => y j^2),mul_add]
  simp_rw [chart_entry_left,chart_entry_right]
  exact add_le_add (forward_root_bound hν hg he hs (fun i => y (.inl i)))
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (forward_cost_one hg)))

theorem physical_chart_symmetric (i j : J) : chartEntry U i j=chartEntry U j i := by
  cases i <;> cases j
  · rename_i a b
    exact congrArg (fun B : Matrix I I ℝ => B b a) (forward_root_symmetric hν hg he hs)
  · rfl
  · rfl
  · simp [chartEntry,eq_comm]

theorem physical_chart_tensor (k : ℕ) :
    ArrayOperatorBound (tensorEntry (k:=k) (chartEntry U)) (forwardCost ν g^k) ∧
    ArrayOperatorBound (fun a b : Fin k → J => tensorEntry (chartEntry U) b a) (forwardCost ν g^k) := by
  have a := tensor_array_bound _ (physical_chart_bound (n:=n) (M:=M) hν hg he hs) k
  have e : (fun i j : Fin k → J => tensorEntry (chartEntry U) j i)=tensorEntry (chartEntry U) := by
    funext i j
    exact Finset.prod_congr rfl (fun _ _ => physical_chart_symmetric hν hg he hs _ _)
  rw [e]
  exact ⟨a,a⟩

end
end SlabHeat3D
