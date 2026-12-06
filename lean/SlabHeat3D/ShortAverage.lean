import SlabHeat3D.ShortSourceShift
import SlabHeat3D.ShortMeanComparison
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L : ℝ)

/-- R14 (121), first paragraph. These two comparisons hold before
singling out the three legs. Neither requires a bound on their average. -/
theorem r14_short_average (hν : 0<ν) :
    ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε T ξ R : ℝ)
      (he : 0≤ε) (hs : 3*ε<ν^4) (X : ∀ i,(a i).Input n M),
      0<n → 0<R → R≤T → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := diagramSum a X U
      let A := harmonicMean U R Z
      let r := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
      (∀ x,Z (slabReflection x)= -Z x) →
      MemLp A 2 (gibbs n M ν 1 ε) ∧
      ‖r Z-r A‖≤R*(shortRate n ε T ξ*C) ∧
      |testPower ν 1 ε A-slabPower (referenceGibbs U) A|≤C*ε := by
  obtain ⟨K,h⟩ := r14_120 a ν L hν
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro n M _ ε T ξ R he hs X hn hR rt ok bd U Z A r odd
  have ht := hR.le.trans rt
  have m := phase_polys_growth (diagram_mean_read hν he hs a X hR.le).1
  refine ⟨temperate_complex_mem hν zero_le_one he m,
    short_source_shift hν he hs a X hn ht ξ hR (le_max_right _ _) ?_,
    mean_power_difference hν he hs a X hR odd ?_⟩
  · intro t p
    obtain ⟨f,g,b,_⟩ := h n M ε t t he hs X p p ok bd odd
    exact ⟨f,g,b.trans (le_max_left _ _)⟩
  · intro t u p q
    exact (h n M ε t u he hs X p q ok bd odd).2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)

end
end SlabHeat3D.EulerSum
