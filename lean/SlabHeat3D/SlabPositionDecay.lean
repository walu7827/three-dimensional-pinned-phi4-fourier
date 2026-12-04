import SlabHeat3D.ScalarDecay
import SlabHeat3D.ReturnCovarianceTail
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

/-- Round 4 (26). The small coupling threshold and decay constant are
uniform in both sizes, both sites, and the entire crossing window. -/
theorem slab_position_decay {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ), 0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)) :=
  position_decay_of_local_scalar hν hb ha (Dispersion.local_scalar_dispersion hν)

/-- The native column of the inverse self-consistent stiffness evolved
by the two-face drift. The source is i and the output is j. -/
theorem slab_covariance_decay {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ), 0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let H := physicalHartree n M hν (by norm_num : (0:ℝ)≤1) hε hs
      ∀ i j : Site n M, |(hartreeState U U⁻¹ t (H⁻¹.col i,0)).1 j|≤C*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_position_decay hν hb ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst aspect ε hε he hs t ht le U H i j
  rw [←physical_native_position_covariance]
  exact (position_reading_le_maximum _ _ _ _ _).trans (h n M aspect ε hε he hs t ht le)

end
end SlabHeat3D
