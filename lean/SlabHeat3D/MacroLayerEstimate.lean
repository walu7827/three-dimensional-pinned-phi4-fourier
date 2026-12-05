import SlabHeat3D.TriangularLayerWeights
import SlabHeat3D.LayerGradeError
import SlabHeat3D.MinimumWindows
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

/-- R21 (183) for the original phase and triangular weights. The
quadratic input size remains visible, so uniformity for any particular
family of tests requires its own matrix bound. -/
theorem macro_layer_estimate {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E c : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<c ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε),ε≤E → ∀ hs : 3*ε<ν^4,
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
      ∀ (K : ComplexSlots (SlabCoord (Site n M)) 2) (j : ℕ) (R : ℕ → ℝ)
        (w : ℝ → ℂ) (ξ : ℝ),0<j → 0<R 0 → R 0≤B*n →
        (∑ i ∈ (range j).erase 0,R i)≤n →
        (∀ i ∈ Set.Ico 1 j,1≤R i) → AntitoneOn R (Set.Ico 1 j) →
        MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))) →
        let weights := paperWeights R w ξ
        let Y := layerY U R weights K j
        let P := laterProduct R j
        let a := markIntegral (R 0) w
        let d := timeSize (R 0) w
        layerSize Y+layerSize (nextLayerX U R weights K j)≤
          layerFactor c j*(P*(d*layerSize K)) ∧
        ∀ h ∈ Icc (0:ℝ) ((B+1)*n-∑ i ∈ range j,R i),
          pairAtTime U h Y≤layerFactor c j*
            (P*((if j=1 then a else a+d/Real.sqrt (R (j-1)))*layerSize K)) := by
  obtain ⟨E,c,ep,es,cp,g⟩ := uniform_layer_control hν (show 0≤B+1 by linarith) ha
  refine ⟨E,c,ep,es,cp,?_⟩
  intro n M inst aspect ε he small hs U K j R w ξ hj first t budget dur mono hw
  have win : (∑ i ∈ range j,R i)≤(B+1)*n := by
    have h := sum_erase_add _ R (mem_range.mpr hj)
    linarith
  have q := unequal_windows (g n M aspect ε he small hs) K hj first
    (fun i _ => paper_weight_mem ξ hw i)
    (fun i hi => ⟨dur i hi,paper_weight_unit w ξ hi.1 (zero_lt_one.trans_le (dur i hi))⟩)
    mono win
  rw [(first_weight_sizes R w ξ).1,(first_weight_sizes R w ξ).2] at q
  exact q

end
end SlabHeat3D
