import SlabHeat3D.FrequencyPacketRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "G" => gibbs n M ν 1 e

include p he hn
/-- Use (102) on the actual interval between the two observations. -/
theorem response_source_gap {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    let d := oscillatorySource (n:=n) (M:=M) ν 1 e b 0-oscillatorySource ν 1 e a 0
    MemLp d 2 G ∧ (∫ x,‖d x‖^2 ∂G)≤area M*(b-a) := by
  let F := fun (x : Ph) (t : ℝ) => (trueSource ν 1 e t x:ℂ)*portPhase 0 t
  obtain ⟨K,_,h⟩ := transition_source_envelope (M:=M) p zero_le_one he hn b.toNNReal
  have i (x : Ph) : IntegrableOn (F x) (Ioc 0 b) := by
    refine (integrable_const (|K x|)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        (transition_source_measurable p zero_le_one he).of_uncurry_right).mul
          (phase_cont 0).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold F
    rw [norm_mul,port_phase_unit,mul_one,Complex.norm_real]
    exact (h t ⟨ht.1.le,ht.2.trans (Real.le_coe_toNNReal b)⟩ x).trans (le_abs_self _)
  have eq : oscillatorySource (n:=n) (M:=M) ν 1 e b 0-oscillatorySource ν 1 e a 0=
      fun x => ∫ t in Ioc a b,F x t := by
    funext x
    have g := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr ((i x).mono_set (Ioc_subset_Ioc le_rfl hab)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((i x).mono_set (Ioc_subset_Ioc ha le_rfl)))
    rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (ha.trans hab)] at g
    change (∫ t in Ioc 0 b,F x t)-(∫ t in Ioc 0 a,F x t)=_
    rw [←g,add_sub_cancel_left]
  have w : MemLp (portPhase 0) 2 (volume.restrict (Ioc a b)) := by
    rw [memLp_two_iff_integrable_sq_norm (phase_cont 0).aestronglyMeasurable]
    simp only [port_phase_unit,one_pow]
    exact integrable_const _
  rw [eq]
  obtain ⟨m,v⟩ := complex_weighted_source (M:=M) p zero_le_one he hn ha w
  exact ⟨m,v.trans_eq (by simp [port_phase_unit,Real.volume_real_Ioc,sub_nonneg.mpr hab])⟩

end
end SlabHeat3D
