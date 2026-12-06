import SlabHeat3D.SixthMiddleLimit
import SlabHeat3D.PhysicalWickBlocks
import SlabHeat3D.AppellLabels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {α : Type*} [DecidableEq α]
local infixl:70 " ⋆ₛ " => subsetProduct

/-- Coefficients of the true moment series divided by the harmonic one.
Labels mark occurrences even when two observables coincide. -/
def momentRatio148 (f h : Finset α → ℝ) := f ⋆ₛ reciprocalMoment h

theorem ratio148_unit {f h : Finset α → ℝ} (a : f ∅=1) (b : h ∅=1) :
    momentRatio148 f h ∅=1 := by
  have e := congrFun (reciprocal_moment_identity h b) ∅
  rw [subset_product_empty,b,one_mul] at e
  simp [momentRatio148,subset_product_empty,a,e,emptyCoefficient]

theorem ratio148_log {f h : Finset α → ℝ} (a : f ∅=1) (b : h ∅=1)
    {s : Finset α} (hs : s.Nonempty) :
    partitionCumulant (momentRatio148 f h) s=partitionCumulant f s-partitionCumulant h s := by
  have e := labelled_log_product _ h (ratio148_unit a b) b hs
  have u : momentRatio148 f h ⋆ₛ h=f := by
    rw [momentRatio148,subset_product_assoc,subset_product_comm (reciprocalMoment _),
      reciprocal_moment_identity h b,subset_product_unit]
  rw [u] at e
  exact eq_sub_of_add_eq e.symm

theorem ratio148_change {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ H : Measure Ω₀)
    [IsProbabilityMeasure μ] (F : α → Ω₀ → ℝ) (x : Ω₀) :
    (fun b => appellCoefficient H F b x)=
      (fun b => appellCoefficient μ F b x) ⋆ₛ momentRatio148 (labelMoment μ F) (labelMoment H F) := by
  rw [momentRatio148,←subset_product_assoc,appell_normalization]
  rfl

/-- An odd total size forces at least one odd connected block. -/
theorem ratio148_odd {r : Finset α → ℝ} (one : r ∅=1)
    (odd : ∀ b : Finset α,Odd b.card → partitionCumulant r b=0)
    (s : Finset α) (o : Odd s.card) : r s=0 := by
  rw [moment_from_log r one,partitionExp]
  apply sum_eq_zero
  intro p _
  have h (b : Finset α) : (-1:ℝ)^b.card*partitionCumulant r b=partitionCumulant r b := by
    rcases Nat.even_or_odd b.card with e|e
    · rw [e.neg_one_pow,one_mul]
    · rw [odd b e,mul_zero]
  have d : (∏ b ∈ p.parts,(-1:ℝ)^b.card*partitionCumulant r b)=
      ∏ b ∈ p.parts,partitionCumulant r b := prod_congr rfl (fun b _ => h b)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,p.sum_card_parts,o.neg_one_pow] at d
  linarith only [d]

end
end SlabHeat3D.EulerSum
