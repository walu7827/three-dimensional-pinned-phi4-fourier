import SlabHeat3D.GraphDifference
import SlabHeat3D.SlotComponentSum
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

open MeasureTheory
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem WeightBound.mono {W : S → (K → S) → ℂ} {C D : ℝ}
    (h : WeightBound W C) (e : C≤D) : WeightBound W D := by
  obtain ⟨b,p,q⟩ := h
  exact ⟨b,p,q.trans e⟩

theorem WeightBound.weight {W : S → (K → S) → ℂ} {C D : ℝ}
    (h : WeightBound W C) {w : S → ℂ} (d : ∀ p,‖w p‖≤D) :
    WeightBound (fun p z => w p*W p z) (D*C) := by
  obtain ⟨b,t,q⟩ := h
  have dp := (norm_nonneg _).trans (d 0)
  refine ⟨fun u => D*b u,fun u p => ?_,?_⟩
  · have e : blockWeight (fun p z => w p*W p z) u p=w p*blockWeight W u p := by
      simp only [blockWeight,mul_sum,mul_ite,mul_zero]
    rw [e,norm_mul]
    exact mul_le_mul (d p) (t u p) (norm_nonneg _) dp
  · rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left q dp

theorem empty_weight [IsEmpty K] (w : S → ℂ) {D : ℝ} (d : ∀ p,‖w p‖≤D) :
    WeightBound (fun p (_ : K → S) => w p) D := by
  refine ⟨fun _ => D,fun u p => ?_,?_⟩
  · rw [blockWeight,Fintype.sum_unique,if_pos (Subsingleton.elim (offsets p _) u)]
    exact d p
  · simp

/-- The first occurrence anchors the block. Each occurrence keeps its
own position or momentum component, even at coincident sites. -/
def occurrence (p : S) (z : K → S) : Option K → S :=
  fun i => i.elim p z

def coordinate (b : Option K → Bool) (p : S) (z : K → S) (i : Option K)
    (x : Phase n M) : ℝ :=
  energyChart 1 x (if b i then Sum.inr (occurrence p z i) else Sum.inl (occurrence p z i))

omit [Fintype K] [DecidableEq K] in
theorem coordinate_test (b : Option K → Bool) (p : S) (z : K → S) (i : Option K) :
    SiteTest (occurrence p z i) 4 (coordinate b p z i) := by
  unfold coordinate
  split
  · exact raw_component_test (Sum.inr _)
  · exact raw_component_test (Sum.inl _)

def someLeg (K : Type*) : K ↪ Option K := ⟨some,Option.some_injective _⟩

theorem other_legs (K : Type*) [Fintype K] [DecidableEq K] :
    (univ : Finset (Option K)).erase none=univ.map (someLeg K) := by
  ext i
  cases i <;> simp [someLeg]

/-- Ordinary graph vertices carry only their diagonal weight. A block
vertex additionally carries the joint cumulant of its physical coordinates. -/
def physicalVertex (μ : Measure (Phase n M)) (b : Option K → Bool) (w : S → ℂ)
    (p : S) (z : K → S) : ℂ :=
  if Fintype.card K=0 then w p else
    w p*(jointCumulant μ (coordinate b p z) univ : ℂ)

def vertexCost (ν g : ℝ) (k : ℕ) :=
  max 1 (max (summedRankCost ν g 4 (k+1))
    (summedRankCost ν g (max 4 (1+6*(1/ν^2))) (k+1+1)))

end
end EulerSum
end SlabHeat3D
