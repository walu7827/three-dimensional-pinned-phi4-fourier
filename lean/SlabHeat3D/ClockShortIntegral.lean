import SlabHeat3D.ClockContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Keep the same clock l on both legs throughout the u integration. -/
def clockShort (n M : ℕ) [NeZero M] {ν ε : ℝ} (p : 0<ν) (he : 0≤ε)
    (U q l : ℝ) := ∫ u in Set.Ioc 0 U,clockContraction n M p he q l u

def averagedShort (ν ℓ U q l : ℝ) := ∫ u in Set.Ioc 0 U,averagedFour ν ℓ l q u

theorem clock_short_measurable (n M : ℕ) [NeZero M] {ν ε : ℝ}
    (p : 0<ν) (he : 0≤ε) (U : ℝ) :
    Measurable (Function.uncurry (clockShort n M p he U)) :=
  measurable_slice (volume.restrict (Set.Ioc 0 U)) (clock_contraction_measurable n M p he)

theorem clock_short_bound {ν : ℝ} (p : 0<ν) (U : ℝ) :
    ∃ D : ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (he : 0≤ε)
      (q l : ℝ),‖clockShort n M p he U q l‖≤D := by
  obtain ⟨B,_,b⟩ := clock_contraction_bound p
  exact ⟨B*volume.real (Set.Ioc 0 U),fun n M _ _ he q l =>
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (fun u hu => b n M he q l u hu.1.le)⟩

private theorem fixed_short_limit (U q l : ℝ) (f : ℕ → ℝ → ℝ → ℝ → ℂ)
    (g : ℝ → ℂ) (m : ∀ n,Measurable (fun x : (ℝ × ℝ) × ℝ => f n x.1.1 x.1.2 x.2))
    (B : ℝ) (b : ∀ n u,0≤u → ‖f n q l u‖≤B)
    (t : ∀ u,0≤u → Tendsto (fun n => f n q l u) atTop (𝓝 (g u))) :
    Tendsto (fun n => ∫ u in Set.Ioc 0 U,f n q l u) atTop
      (𝓝 (∫ u in Set.Ioc 0 U,g u)) := by
  have v (n) : Measurable (f n q l) :=
    (m n).comp ((measurable_const (a := (q,l))).prodMk measurable_id)
  have a : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 U)),0≤u :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1.le)
  exact tendsto_integral_of_dominated_convergence (F := fun n => f n q l) (f := g)
    (fun _ => B) (fun n => (v n).aestronglyMeasurable) (integrable_const _)
    (fun n => a.mono (b n)) (a.mono t)

theorem clock_short_limit {ν ℓ : ℝ} (p : 0<ν)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (U q l : ℝ) :
    Tendsto (fun n => clockShort n (m n) p (he n) U q l) atTop
      (𝓝 (averagedShort ν ℓ U q l)) := by
  obtain ⟨B,_,b⟩ := clock_contraction_bound p
  unfold clockShort averagedShort
  exact fixed_short_limit U q l (fun n => clockContraction n (m n) p (he n))
    (averagedFour ν ℓ l q) (fun n => clock_contraction_measurable n (m n) p (he n))
    B (fun n => b n (m n) (he n) q l) (clock_contraction_limit p ε m he scale hm q l)

theorem averaged_short_measurable {ν ℓ : ℝ} (p : 0<ν)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (U : ℝ) :
    Measurable (Function.uncurry (averagedShort ν ℓ U)) :=
  measurable_of_tendsto_metrizable (fun n => clock_short_measurable n (m n) p (he n) U)
    (tendsto_pi_nhds.mpr fun x => clock_short_limit p ε m he scale hm U x.1 x.2)

end
end SlabHeat3D
