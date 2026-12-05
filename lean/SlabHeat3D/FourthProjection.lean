import SlabHeat3D.FourthMatrix
import SlabHeat3D.FourthCrossOrthogonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

theorem fourth_projection_add {U : Root} {f g : Ph → ℂ} {A B : Quad}
    (h : IsHarmonicTwo U f (fourthWick U A)) (k : IsHarmonicTwo U g (fourthWick U B)) :
    IsHarmonicTwo U (f+g) (fourthWick U (A+B)) := by
  refine ⟨⟨_,rfl⟩,fun L => ?_⟩
  rw [fourth_wick_add,add_sub_add_comm]
  exact Submodule.add_mem _ (h.2 L) (k.2 L)

theorem fourth_projection_scale {U : Root} {f : Ph → ℂ} {A : Quad}
    (z : ℂ) (h : IsHarmonicTwo U f (fourthWick U A)) :
    IsHarmonicTwo U (z • f) (fourthWick U (z • A)) := by
  refine ⟨⟨_,rfl⟩,fun L => ?_⟩
  rw [fourth_wick_scale,←smul_sub]
  exact Submodule.smul_mem _ _ (h.2 L)

theorem fourth_projection_sum {α : Type} [Fintype α] {U : Root}
    {f : α → Ph → ℂ} {A : α → Quad}
    (h : ∀ i,IsHarmonicTwo U (f i) (fourthWick U (A i))) :
    IsHarmonicTwo U (∑ i,f i) (fourthWick U (∑ i,A i)) := by
  refine ⟨⟨_,rfl⟩,fun L => ?_⟩
  rw [fourth_wick_sum,←sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (h i).2 L

theorem fourth_cross_projection (p q r : J → ℝ) :
    IsHarmonicTwo W (fun x => ((fourthCube W r x*fourthTriple W p q x:ℝ):ℂ))
      (fourthWick W (fourthCrossMatrix p q r)) := by
  refine ⟨⟨_,rfl⟩,fun L => ?_⟩
  rw [fourth_cross_matrix_read hν he hs]
  have h := fourth_cross_orthogonal hν he hs p q r L
  simp only [Complex.ofReal_sub] at h
  exact h

end
end SlabHeat3D
