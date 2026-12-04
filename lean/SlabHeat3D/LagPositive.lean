import SlabHeat3D.LagQuadratic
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- Move the observation origin back from the earliest remaining time.
The exact cross terms cancel there, and the dual flow contracts. -/
theorem lag_form_lower (t : ι → ℝ) (i : ι → I) (x : ι → ℝ) (s : Finset ι) :
    ∀ u : ℝ, (∀ a ∈ s, u≤t a) → legMass (lagVector U t i x s u)≤lagForm U t i x s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simp [lagForm,lagVector,legMass]
    obtain ⟨a,ha,m⟩ := s.exists_min_image t h
    have p (b) (hb : b ∈ s.erase a) := m b (mem_of_mem_erase hb)
    have j := ih (s.erase a) (erase_ssubset ha) (t a) p
    have k := lag_insert U t i x (notMem_erase a s) p
    rw [insert_erase ha] at k
    rw [lag_vector_move U t i x s u (t a)]
    apply (coefficient_contraction hν hg hε hs _ (sub_nonneg.mpr (hu a ha))).trans
    linarith only [j,k]

theorem lag_positive [Fintype ι] (t : ι → ℝ) (i : ι → I) :
    (lagMatrix U t i).PosSemidef := by
  classical
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    simp only [conjTranspose_apply,star_trivial,lagMatrix]
    exact lag_swap U _ _ _ _
  intro x
  obtain ⟨u,hu⟩ := (Set.finite_range t).bddBelow
  have k := lag_form_lower hν hg hε hs t i x univ u (fun a _ => hu (Set.mem_range_self a))
  apply le_trans ((leg_mass_nonneg _).trans k)
  simp [lagForm,dotProduct,mulVec,Finset.mul_sum]

theorem lag_diagonal (i : I) :
    lagCov U 0 i i=hartreeProfile n M hν hg hε hs i := by
  rw [native_lag_cov hν hg hε hs,if_neg (lt_irrefl _),
    physical_hartree_state_initial hν hg hε hs]
  exact ((physical_hartree_self_consistent (n := n) (M := M) hν hg hε hs).2.1 i).symm


end
end SlabHeat3D
