import SlabHeat3D.PhysicalParityReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- ρ(h)/(ℓ h) on the original positive window, extended continuously at zero. -/
def tentSlope (ℓ z h : ℝ) : ℂ := ((z^2*Real.exp (-z*h)/ℓ:ℝ):ℂ)

theorem tent_slope_weight (ℓ z : ℝ) {h : ℝ} (hh : 0<h) :
    tentSlope ℓ z h=((recordWeight z h/(ℓ*h):ℝ):ℂ) := by
  unfold tentSlope recordWeight
  congr 1
  by_cases l : ℓ=0
  · simp [l]
  field_simp

theorem tent_slope_cont (ℓ z : ℝ) : Continuous (tentSlope ℓ z) := by
  unfold tentSlope
  fun_prop

/-- For a cumulative impact at r and response at b, the indicator reads r+b. -/
def faceTail (ℓ z δ B t : ℝ) : ℂ :=
  ∫ h in Ioc δ B,tentSlope ℓ z h*hitBy t (ℓ*h)

theorem face_tail_meas (ℓ z δ B : ℝ) : Measurable (faceTail ℓ z δ B) := by
  have m : Measurable (fun x : ℝ × ℝ => tentSlope ℓ z x.2*hitBy x.1 (ℓ*x.2)) :=
    ((tent_slope_cont ℓ z).measurable.comp measurable_snd).mul
      (hit_by_measurable.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc δ B))).measurable

theorem face_tail_bound (ℓ z δ B t : ℝ) :
    ‖faceTail ℓ z δ B t‖≤∫ h in Ioc δ B,‖tentSlope ℓ z h‖ := by
  apply norm_integral_le_of_norm_le ((tent_slope_cont ℓ z).norm.integrableOn_Ioc)
  exact ae_of_all _ fun h => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hit_by_bound _ _)

theorem face_tail_integrable (ℓ z δ B b T : ℝ) :
    IntegrableOn (fun r => faceTail ℓ z δ B (r+b)) (Ioc 0 T) :=
  (integrable_const _).mono' (((face_tail_meas ℓ z δ B).comp
    (measurable_id.add measurable_const)).aestronglyMeasurable)
    (ae_of_all _ fun _ => face_tail_bound ..)

end
end SlabHeat3D
