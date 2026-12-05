import SlabHeat3D.TentFold
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- The absolute mass is controlled only after integrating over the
convolution argument. Both factors are extended by zero to negative times. -/
theorem positive_fold_mass {x y : ℝ → ℂ} (hx : Integrable x positiveTimes)
    (hy : Integrable y positiveTimes) :
    Integrable (positiveFold x y) volume ∧
    (∫ r,‖positiveFold x y r‖)≤
      (∫ a,‖x a‖ ∂positiveTimes)*(∫ b,‖y b‖ ∂positiveTimes) := by
  let X := (Set.Ioi (0:ℝ)).indicator x
  let Y := (Set.Ioi (0:ℝ)).indicator y
  have i : Integrable X volume := (integrable_indicator_iff measurableSet_Ioi).2 hx
  have j : Integrable Y volume := (integrable_indicator_iff measurableSet_Ioi).2 hy
  let L := ContinuousLinearMap.mul ℝ ℝ
  have k := i.norm.integrable_convolution (L:=L) j.norm
  have p : Integrable (positiveFold x y) volume :=
    integrable_posConvolution hx hy _
  refine ⟨p,(integral_mono p.norm k (fun r => ?_)).trans_eq ?_⟩
  · rw [positiveFold,posConvolution_eq_convolution_indicator x y _ volume]
    change ‖∫ a,X a*Y (r-a)‖≤∫ a,‖X a‖*‖Y (r-a)‖
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun a => X a*Y (r-a))
  · rw [integral_convolution L i.norm j.norm]
    change (∫ a,‖X a‖)*(∫ b,‖Y b‖)=_
    have e (f : ℝ → ℂ) : (∫ a,‖(Set.Ioi (0:ℝ)).indicator f a‖)=
        ∫ a,‖f a‖ ∂positiveTimes := by
      rw [positiveTimes,←integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact ae_of_all _ fun a => by by_cases h : a ∈ Set.Ioi (0:ℝ) <;> simp [Set.indicator,h]
    exact congrArg₂ (· * ·) (e x) (e y)

end
end SlabHeat3D
