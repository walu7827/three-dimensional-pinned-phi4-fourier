import SlabHeat3D.LagSection
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Section measurability in the time Hilbert space. Distances to a dense
sequence are integrals of jointly measurable functions. -/
theorem lag_section_integrable (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    Integrable (lagSection p ℓ s f) W(T) := by
  let Y := ParityTimeSpace T
  letI := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq Y
  let D := fun x : Y => fun i => dist x (u i)^2
  have c : Continuous D := continuous_pi fun i => (continuous_id.dist continuous_const).pow 2
  have j : Function.Injective D := by
    intro x y h
    have e : (fun z => dist x z^2)=(fun z => dist y z^2) :=
      hu.equalizer ((continuous_const.dist continuous_id).pow 2)
        ((continuous_const.dist continuous_id).pow 2) h
    have a : dist x y ^ 2=dist y y ^ 2 := congrFun e y
    rw [dist_self,zero_pow (by decide : 2 ≠ 0),sq_eq_zero_iff] at a
    exact dist_eq_zero.mp a
  have d (i : ℕ) : Measurable (fun w => D (lagSection p ℓ s f w) i) := by
    have v := (Lp.stronglyMeasurable (u i)).comp_measurable
      (show Measurable (fun q : ℝ × ℝ => q.2) from measurable_snd)
    have b := (((lag_value_meas p ℓ s f).sub v).norm.pow 2).integral_prod_right' (ν:=W(T))
    refine Eq.mp (congrArg Measurable ?_) b.measurable
    funext w
    unfold D
    rw [dist_eq_norm,window_square]
    apply integral_congr_ae
    filter_upwards [lag_section_ae p ℓ s f w,Lp.coeFn_sub (lagSection p ℓ s f w) (u i)]
      with t a h
    change ‖lagValue p ℓ s f w t-u i t‖^2=‖(lagSection p ℓ s f w-u i) t‖^2
    rw [h,Pi.sub_apply,a]
  have a := (c.measurableEmbedding j).measurable_comp_iff.mp
    (measurable_pi_lambda (D ∘ lagSection p ℓ s f) d)
  exact (integrable_const (‖jointCollision p‖*‖f‖)).mono' a.aestronglyMeasurable
    (ae_of_all _ (lag_section_bound p ℓ s f))

end
end SlabHeat3D
