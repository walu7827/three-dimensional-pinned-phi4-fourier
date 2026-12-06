import SlabHeat3D.ExitWave
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

private theorem span_shift_law (b : Bool) (j : ℕ) :
    MeasurePreserving (fun x => firstSpan b x+(j:ℝ)) volume volume := by
  have h : MeasurePreserving (firstSpan b) volume volume := by
    cases b
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_sub_left volume (1:ℝ)
  exact (measurePreserving_add_right volume (j:ℝ)).comp h

/-- The first flight and j full traversals take ℓ(span+j)/v units of time.
The outgoing speed v cancels the clock Jacobian except for dx=ℓ dX. -/
theorem exit_clock_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ} (hl : 0<ℓ) (hv : 0<v) (b : Bool) (j : ℕ)
    {A D : ℝ → E} (m : StronglyMeasurable A) (i : Integrable D cellLaw)
    (e : ∀ᵐ x ∂volume, (Ioc 0 T).indicator A (ℓ*((firstSpan b x+j)/v))=
      v • (Ico 0 1).indicator D x) :
    Integrable A W(T) ∧ (∫ r in Ioc 0 T,A r)=ℓ • ∫ x,D x ∂cellLaw := by
  let G := (Ioc 0 T).indicator A
  let L := fun y => G (ℓ/v*y)
  let S := fun x => firstSpan b x+(j:ℝ)
  have a := span_shift_law b j
  have c : StronglyMeasurable L :=
    (m.indicator measurableSet_Ioc).comp_measurable (measurable_const.mul measurable_id)
  have h : L ∘ S =ᵐ[volume] fun x => v • (Ico 0 1).indicator D x := by
    filter_upwards [e] with x hx
    change G (ℓ/v*(firstSpan b x+j))=_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hx
  have u : Integrable ((Ico 0 1).indicator D) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr i
  have k := (a.integrable_comp c.aestronglyMeasurable).mp ((u.smul v).congr h.symm)
  have hp := div_pos hl hv
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mp
    ((integrable_comp_mul_left_iff G hp.ne').mp k),?_⟩
  have q := (a.hasLaw.integral_comp c.aestronglyMeasurable).symm.trans (integral_congr_ae h)
  change (∫ y,G (ℓ/v*y))=_ at q
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp),integral_smul,
    integral_indicator measurableSet_Ico] at q
  rw [←integral_indicator measurableSet_Ioc]
  change (∫ y,G y)=ℓ • ∫ x in Ico 0 1,D x
  calc
    _ = (ℓ/v) • ((ℓ/v)⁻¹ • ∫ y,G y) := (smul_inv_smul₀ hp.ne' _).symm
    _ = _ := by rw [q,smul_smul,div_mul_cancel₀ _ hv.ne']

end
end SlabHeat3D
