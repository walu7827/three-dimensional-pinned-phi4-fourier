import SlabHeat3D.Down218Read
import SlabHeat3D.Return197Discard
import SlabHeat3D.Return197Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+3)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

open Classical

/-- Fixed-degree cost of summing precisely the discarded permutations. -/
def oldCost218 (ν : ℝ) (k : ℕ) :=
  ‖permWeight197 k‖*((univ.filter (fun σ : Equiv.Perm (Fin (k+3)) => hasOld197 σ)).card*(readingScale ν^2))

theorem oldCost_nonneg218 (ν : ℝ) (k : ℕ) : 0≤oldCost218 ν k := by
  unfold oldCost218
  positivity

theorem old_triple218 {δ : ℝ} (y : Y)
    (q : ∀ e : MarkLayout (k+3) (k+1),(∃ j : Fin 2,3≤(e (.inl j)).val) →
      ∀ σ c,size193 σ W 0 e c y≤δ) :
    layerSize (return197 W true (Equiv.refl _) (symSlots y)-
      kept197 W true (fun _ : Unit => y))≤oldCost218 ν k*δ := by
  have h := discard_bound197 W true (fun _ : Unit => y)
  simp only [Fintype.sum_unique] at h
  refine h.trans ?_
  unfold oldCost218
  rw [mul_assoc, mul_assoc,←nsmul_eq_mul,←sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (norm_nonneg _)
  intro σ hs
  obtain ⟨τ,old,eq⟩ := choose_pair197 σ (mem_filter.mp hs).2
  rw [eq W y]
  exact (third_bound197 p a s true τ y).trans
    (mul_le_mul_of_nonneg_left (q (pair197 τ) old _ _) (sq_nonneg _))

end
end SlabHeat3D.EulerSum
