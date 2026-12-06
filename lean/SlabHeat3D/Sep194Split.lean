import SlabHeat3D.Sep194Blocks
import SlabHeat3D.Sep194Gram
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

open Classical
variable {l : ℕ}
local notation "γ" => gibbs n M ν 1 ε
local notation "A" => leftLabels (Fin k) (Fin l)

include p a s in
/-- R22 (194), first two bullets. In the physical basis the equal
degree sector retains the all-pair sum. Every other contributing
partition has two distinct input labels in one crossing block. -/
theorem split194 (le : k≤l) (x : Fin k → J) (y : Fin l → J) :
    let f := fun q : Finpartition (Finset.univ : Finset (Fin k ⊕ Fin l)) =>
      ∏ b ∈ q.parts,jointCumulant γ
        (fun i z => energyChart 1 z (Sum.elim x y i)) b
    rawAppellGram γ x y=
      (if k=l then ∑ q ∈ crossingPartitions A Finset.univ with
        (∀ b ∈ q.parts,b.card=2),f q else 0)+
      ∑ q ∈ crossingPartitions A Finset.univ with twoInputs194 q,f q := by
  intro f
  have eq : rawAppellGram γ x y=∑ q ∈ crossingPartitions A Finset.univ,f q := by
    have h := (raw_appell_expansion p zero_le_one a s
      (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) x y).2
    unfold rawCumulant at h
    rw [static_law_actual] at h
    exact h
  rw [eq,←sum_filter_add_sum_filter_not _ twoInputs194 f,add_comm]
  congr 1
  by_cases h : k=l
  · rw [if_pos h,sum_filter,sum_filter]
    apply sum_congr rfl; intro q hq
    simp only [blocks194 hq le,h,true_and]
  rw [if_neg h,sum_filter]
  apply sum_eq_zero; intro q hq
  exact if_neg (fun a => h (((blocks194 hq le).mp a).1))

end
end SlabHeat3D.EulerSum
