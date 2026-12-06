import SlabHeat3D.PhysicalFaceWeak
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

def timeExtend (f : ParityTimeSpace T) := (Ioc 0 T).indicator (⇑f)

theorem window_square (f : ParityTimeSpace T) :
    ‖f‖^2=∫ t in Ioc 0 T,‖f t‖^2 := by
  apply Complex.ofReal_injective
  have e : ⟪f,f⟫_ℂ=(‖f‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,←e,L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change ⟪f t,f t⟫_ℂ=((‖f t‖^2:ℝ):ℂ)
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _

theorem window_shift_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂W(T),P t) (d : ℝ) :
    ∀ᵐ t ∂W(T), t+d ∈ Ioc 0 T → P (t+d) :=
  ae_restrict_of_ae ((measurePreserving_add_right volume d).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp h))

theorem window_shift_mem (f : ParityTimeSpace T) (d : ℝ) :
    MemLp (fun t => timeExtend f (t+d)) 2 volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioc).mpr (Lp.memLp f)).comp_measurePreserving
    (measurePreserving_add_right volume d)

theorem window_shift_contract (f : ParityTimeSpace T) (d : ℝ) :
    (∫ t in Ioc 0 T,‖timeExtend f (t+d)‖^2) ≤ ‖f‖^2 := by
  have i := window_shift_mem f d
  have j := (memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mp i
  refine (setIntegral_le_integral j (ae_of_all _ fun t => sq_nonneg _)).trans_eq ?_
  rw [integral_add_right_eq_self (fun t => ‖timeExtend f t‖^2),window_square,
    ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    by_cases h : t ∈ Ioc 0 T <;> simp [timeExtend,h]

end
end SlabHeat3D
