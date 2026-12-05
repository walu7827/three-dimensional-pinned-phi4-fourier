import SlabHeat3D.PermutedLayer
import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

/-- R20 (177), R21 (183). The constant for inheriting both old marks
is chosen before the slab, degree, remaining time and permutation.
This is a single labelled term, before the multiplicity in R. -/
theorem uniform_inherited_read {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε),ε≤E → ∀ hs : 3*ε<ν^4,
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
      ∀ R D H h : ℝ,0<R → R≤B*n → 0≤h → h≤D-R →
      ∀ w : ℝ → ℂ,MemLp w 2 (volume.restrict (Icc (0:ℝ) R)) →
        (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R),‖w t‖≤1) →
      ∀ (k d : ℕ) (e : MarkLayout k d) (p : Equiv.Perm (Fin (k+3))) (c : Fin 2 → Bool)
        (K : ComplexSlots (SlabCoord (Site n M)) (k+1)),
        (∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤H) →
        cLength (timedRead U h ((skipMark (skipMark (skipMark e))).trans p) c
          (layerIntegral U R w (rawRise U⁻¹ K ∘ slotPerm p)))/Real.sqrt (slabVolume n M)≤
          L*Real.sqrt R*H := by
  obtain ⟨E,C,ep,es,cp,decay⟩ := slab_position_decay hν hb ha
  refine ⟨E,Real.sqrt (12*(C*(1/ν^2)^2)),ep,es,by positivity,?_⟩
  intro n M inst aspect ε he small hs U R D H h hR r hp hr w hw unit k d e p c K prev
  rw [permuted_layer_read U hw]
  exact inherited_sqrt_time hν (by norm_num : (0:ℝ)≤1) he hs hR cp.le
    (fun t ht => decay n M aspect ε he small hs t ht.1 (ht.2.trans r))
    hw unit hp hr e c K prev
end
end SlabHeat3D
