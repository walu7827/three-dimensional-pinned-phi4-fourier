import SlabHeat3D.SourceTimeShear
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

theorem source_inner_clock {g : ℝ → ℝ → ℝ → ℂ}
    (c : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ u in 0..p.2,g p.1 u (p.2-u)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (p : ℝ × ℝ) u => g p.1 u (p.2-u))
    (c.comp ((continuous_fst.fst).prodMk
      (continuous_snd.prodMk (continuous_fst.snd.sub continuous_snd)))) continuous_snd

theorem source_time_simplex {T : ℝ} (ht : 0≤T) {w : ℝ → ℂ} (cw : Continuous w)
    (stop : ∀ t,T≤t → w t=0) {g : ℝ → ℝ → ℝ → ℂ}
    (c : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    (∫ t in 0..T,w t*∫ s in 0..t,∫ u in 0..t-s,g s u (t-s-u))=
      ∫ s in 0..T,∫ u in 0..T,∫ v in 0..T,w (s+(u+v))*g s u v := by
  rw [source_time_shear ht cw stop (f:=fun s r => ∫ u in 0..r,g s u (r-u)) (source_inner_clock c)]
  apply intervalIntegral.integral_congr
  intro s h
  rw [uIcc_of_le ht] at h
  exact source_time_shear ht (w:=fun r => w (s+r))
    (cw.comp (continuous_const.add continuous_id))
    (fun t a => stop _ (a.trans (le_add_of_nonneg_left h.1))) (f:=g s)
    (c.comp (continuous_const.prodMk continuous_id))

/-- Enlarging the first time domain to the face half-line is justified
only after the weight on total time has been restored. -/
theorem extend_source_clock {T : ℝ} {S : Set ℝ} (m : MeasurableSet S)
    (sub : Ioc 0 T ⊆ S) (pos : S ⊆ Ioi 0) {f : ℝ → ℂ} (stop : ∀ t,T≤t → f t=0) :
    (∫ t in S,f t)=∫ t in Ioc 0 T,f t :=
  setIntegral_eq_of_subset_of_forall_diff_eq_zero m sub fun t h =>
    stop t (le_of_not_ge fun u => h.2 ⟨pos h.1,u⟩)

end
end SlabHeat3D
