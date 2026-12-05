import SlabHeat3D.SymbolAlgebra
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

def frameAngles (q : FrameSpace) := symbolAngles (framePoint q)

theorem frame_angles_measurable : Measurable frameAngles :=
  (symbol_angles_cont.comp (by unfold framePoint; fun_prop : Continuous framePoint)).measurable

def angleLaw := frameLaw.map frameAngles

instance angle_probability : IsProbabilityMeasure angleLaw :=
  Measure.isProbabilityMeasure_map frame_angles_measurable.aemeasurable

theorem frame_angles_preserving : MeasurePreserving frameAngles frameLaw angleLaw :=
  ⟨frame_angles_measurable,rfl⟩

private def turn (k : WaveCircle) : ℝ :=
  ((AddCircle.measurableEquivIco (2*π) 0 k).val)/(2*π)

private theorem turn_measurable : Measurable turn :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable).div_const _

private theorem turn_angle {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : turn (unitAngle x)=x := by
  have p : 0<2*π := by positivity
  have b : 2*π*x ∈ Ico (0:ℝ) (0+2*π) :=
    ⟨mul_nonneg p.le hx.1,by simpa using mul_lt_mul_of_pos_left hx.2 p⟩
  change ((AddCircle.equivIco (2*π) 0 (↑(2*π*x:ℝ))).val)/(2*π)=x
  rw [AddCircle.equivIco_coe_eq b]
  exact mul_div_cancel_left₀ _ p.ne'

def frameTurns (x : SymbolTorus) : FrameSpace :=
  (x.2.1,turn x.1,turn x.2.2.1,turn x.2.2.2)

theorem frame_turns_measurable : Measurable frameTurns :=
  measurable_snd.fst.prodMk ((turn_measurable.comp measurable_fst).prodMk
    ((turn_measurable.comp measurable_snd.snd.fst).prodMk
      (turn_measurable.comp measurable_snd.snd.snd)))

theorem frame_turns_inverse : ∀ᵐ q ∂frameLaw,frameTurns (frameAngles q)=q := by
  filter_upwards [frame_interior] with q h
  simp only [frameTurns,frameAngles,symbolAngles,framePoint,turn_angle (Ioo_subset_Ico_self h.1),
    turn_angle h.2.1,turn_angle h.2.2,Prod.mk.eta]

/-- The half-open representatives recover every L² class. In particular,
no periodic matching condition is imposed on the two wall values. -/
theorem frame_pullback_surjective :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ frameAngles frame_angles_preserving
      (E:=ℂ) (p:=2)) := by
  intro f
  let v := (f : FrameSpace → ℂ) ∘ frameTurns
  have a : AEStronglyMeasurable v angleLaw :=
    ((Lp.stronglyMeasurable f).comp_measurable frame_turns_measurable).aestronglyMeasurable
  have b : MemLp v 2 angleLaw := by
    apply (memLp_map_measure_iff a frame_angles_measurable.aemeasurable).mpr
    apply (Lp.memLp f).ae_eq
    filter_upwards [frame_turns_inverse] with q h
    simp [v,h]
  refine ⟨b.toLp v,Lp.ext ?_⟩
  refine (Lp.coeFn_compMeasurePreserving _ frame_angles_preserving).trans ?_
  filter_upwards [frame_turns_inverse,
    frame_angles_preserving.quasiMeasurePreserving.ae b.coeFn_toLp] with q h e
  simpa [v,h] using e

end
end SlabHeat3D
