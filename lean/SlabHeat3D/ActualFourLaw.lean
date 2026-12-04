import SlabHeat3D.ActualFourBound
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M
variable {ν g ε : ℝ}
local notation "μ₀" => preparedLaw n M ν g ε

def actualKernel (ν g ε : ℝ) (c : Field n M) (a b d e : P) :=
  ∫ z, sampleKernel c (actualField ν g ε z) a b d e ∂preparedLaw n M ν g ε

theorem nearby_times (p : FourTimes) : ∃ s, ∀ᶠ q in 𝓝 p, beforeTime q s := by
  let m := fun q : FourTimes => max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2))
  have a : Continuous m := by unfold m; fun_prop
  refine ⟨m p+1,?_⟩
  filter_upwards [a.continuousAt.eventually_lt continuousAt_const (lt_add_one (m p))] with q h
  simpa only [m,beforeTime,max_le_iff] using h.le

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem actual_field_meas (i : I) :
    Measurable (fun p : ℝ × Ω => actualField ν g ε p.2 (p.1,i)) :=
  measurable_uncurry_of_continuous_of_measurable
    (u:=fun t z => actualField ν g ε z (t,i)) (fun z => actual_field_cont hν hg he z i)
    (fun t => (siteQ i).continuous.measurable.comp (microPath_measurable_at hν hg he 0 t))

theorem actual_four_meas (c : Field n M) (i j k l : I) :
    Measurable (Function.uncurry (actualFour ν g ε c i j k l)) := by
  have a (d : I) (f : FourTimes → ℝ) (m : Measurable f) :
      Measurable (fun z : FourTimes × Ω => actualField ν g ε z.2 (f z.1,d)^2-c d) :=
    (((actual_field_meas hν hg he d).comp ((m.comp measurable_fst).prodMk
      measurable_snd)).pow_const 2).sub measurable_const
  exact (((a i Prod.fst measurable_fst).mul (a j (fun p => p.2.1) (by fun_prop))).mul
    (a k (fun p => p.2.2.1) (by fun_prop))).mul (a l (fun p => p.2.2.2) (by fun_prop))

theorem actual_four_cont (c : Field n M) (i j k l : I) (z : Ω) :
    Continuous (fun p => actualFour ν g ε c i j k l p z) := by
  have a (d : I) : Continuous (fun t => actualField ν g ε z (t,d)^2-c d) :=
    ((actual_field_cont hν hg he z d).pow 2).sub continuous_const
  exact ((((a i).comp continuous_fst).mul ((a j).comp continuous_snd.fst)).mul
    ((a k).comp continuous_snd.snd.fst)).mul ((a l).comp continuous_snd.snd.snd)

theorem actual_kernel_cont (c : Field n M) (i j k l : I) :
    Continuous (fun p : FourTimes =>
      actualKernel ν g ε c (p.1,i) (p.2.1,j) (p.2.2.1,k) (p.2.2.2,l)) := by
  change Continuous (fun p => ∫ z, actualFour ν g ε c i j k l p z ∂μ₀)
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨s,e⟩ := nearby_times p
  obtain ⟨B,m,b⟩ := actual_four_envelope hν hg he c i j k l s
  refine continuousAt_of_dominated ?_ ?_ m ?_
  · exact Eventually.of_forall fun q =>
      (actual_four_meas hν hg he c i j k l).of_uncurry_left.aestronglyMeasurable
  · exact e.mono fun q h => ae_of_all _ (b q h)
  · exact ae_of_all _ (fun z => (actual_four_cont hν hg he c i j k l z).continuousAt)

theorem actual_graph_cont (V : VType) (c : Field n M) :
    Continuous (pairedGraph V ε (actualKernel ν g ε c)) := by
  apply paired_graph_continuous
  rintro ⟨i,k,j,l,b,d⟩
  exact (chain_continuous V (i,k,j,l,b,d)).mul
    ((actual_kernel_cont hν hg he c i j k l).comp continuous_snd)


end
end SlabHeat3D
