import SlabHeat3D.ActualFourLaw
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

def actualTerm (ν g ε : ℝ) (V : VType) (c : Field n M) (v : PairIndex n M)
    (s : ℝ) (p : FourTimes) (z : Ω) :=
  pairedTerm V (sampleKernel c (actualField ν g ε z)) v (s,p)

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem actual_term_integrable (V : VType) (c : Field n M) (v : PairIndex n M) (s : ℝ) :
    Integrable (Function.uncurry (actualTerm ν g ε V c v s))
      ((volume.restrict (trackDomain s)).prod μ₀) := by
  obtain ⟨i,k,j,l,b,d⟩ := v
  let F := fun p : FourTimes => chainWeight V (i,k,j,l,b,d) (s,p)
  have hc : Continuous F := (chain_continuous V _).comp (continuous_const.prodMk continuous_id)
  have m := (hc.measurable.comp measurable_fst).mul (actual_four_meas hν hg he c i j k l)
  obtain ⟨B,hB,h⟩ := actual_four_envelope hν hg he c i j k l s
  have t : Integrable F (volume.restrict (trackDomain s)) := track_integrable hc s
  refine (t.norm.mul_prod hB).mono' m.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ:=volume) (track_measurable s))] with p hp
  change ‖F p.1*actualFour ν g ε c i j k l p.1 p.2‖ ≤ ‖F p.1‖*B p.2
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ (track_before hp) p.2) (norm_nonneg _)

theorem actual_graph_integral (V : VType) (c : Field n M) (s : ℝ) :
    Integrable (fun z => pairedGraph V ε (sampleKernel c (actualField ν g ε z)) s) μ₀ ∧
    (∫ z, pairedGraph V ε (sampleKernel c (actualField ν g ε z)) s ∂μ₀)=
      pairedGraph V ε (actualKernel ν g ε c) s := by
  letI : IsProbabilityMeasure μ₀ := prepared_probability hν hg he
  have m := fun v => actual_term_integrable hν hg he V c v s
  refine ⟨(integrable_finset_sum Finset.univ (fun v _ =>
    (m v).integral_prod_right)).const_mul _,?_⟩
  change (∫ z, ((3*ε)^2)^2/(2*(M:ℝ)^2) * ∑ v : PairIndex n M,
    (∫ p in trackDomain s, Function.uncurry (actualTerm ν g ε V c v s) (p,z)) ∂μ₀)=_
  rw [integral_const_mul,integral_finset_sum _ (fun v _ => (m v).integral_prod_right)]
  unfold pairedGraph
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [Function.uncurry]
  rw [←integral_integral_swap (m v)]
  rcases v with ⟨i,k,j,l,b,d⟩
  simp only [actualTerm,pairedTerm,actualKernel,integral_const_mul]

theorem actual_square_integral (V : VType) (c : Field n M) {s : ℝ} (ht : 0≤s) :
    let f := fun z => insertionSquare V (fieldRate ε c (actualField ν g ε z)) s
    Integrable f μ₀ ∧ (∫ z, f z ∂μ₀)=pairedGraph V ε (actualKernel ν g ε c) s := by
  dsimp only
  simp_rw [fun z => square_graph V ε c (actual_field_cont hν hg he z) ht]
  exact actual_graph_integral hν hg he V c s


end
end SlabHeat3D
