import SlabHeat3D.Cross198Slope
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "v₀" => hartreeProfile n M p hg he hs
local notation "μ" => staticLaw ν g ε v₀
local notation "W" => Set.Icc (0:ℝ) 1

def derivative198 (a : Fin k → J) (d : Fin 6 → J) :=
  derivWithin (fun t => normalizedGram U (μ t) a d) W 0

theorem derivative_perm198 (σ : Equiv.Perm (Fin k)) (a : Fin k → J) (d : Fin 6 → J) :
    derivative198 p hg he hs (slotPerm σ a) d=derivative198 p hg he hs a d := by
  have hv : ∀ i,0≤v₀ i := fun i => ((physical_hartree_self_consistent p hg he hs).1 i).1.le
  have e (t : ℝ) (ht : t ∈ W) :
      normalizedGram U (μ t) (slotPerm σ a) d=normalizedGram U (μ t) a d := by
    letI := static_probability p hg he v₀ hv ht
    exact normalized_gram_perm U (μ t) σ a d
  unfold derivative198
  apply Filter.EventuallyEq.derivWithin_eq
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact e t ht
  · exact e 0 (by simp)

theorem derivative_lower198 (hk : k<6) (ne : k≠4) (a : Fin k → J) (d : Fin 6 → J) :
    derivative198 p hg he hs a d=0 := by
  have h := ((slope198 p hg he hs hk a d).div_const (gramScale k 6)).derivWithin
    (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 (by simp))
  rw [if_neg ne,mul_zero,zero_div] at h
  exact h

theorem derivative_four198 (a : Fin 4 → J) (d : Fin 6 → J) :
    derivative198 p hg he hs a d=
      ε*(∑ s ∈ powersetCard 1 univ,∑ t ∈ powersetCard 3 univ,
        entry198 p hg he hs a d s t)/gramScale 4 6 := by
  have h := ((slope198 p hg he hs (by decide : 4<6) a d).div_const (gramScale 4 6)).derivWithin
    (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 (by simp))
  rw [if_pos rfl] at h
  exact h

end
end SlabHeat3D.EulerSum
