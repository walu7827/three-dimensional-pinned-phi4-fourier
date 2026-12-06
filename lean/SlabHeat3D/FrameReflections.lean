import SlabHeat3D.SymbolSpace
namespace SlabHeat3D
open MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

private theorem turn_reflection_preserving :
    MeasurePreserving (fun x : ℝ => 1-x) cellLaw cellLaw := by
  have e : (fun x : ℝ => 1-x) ⁻¹' Ico 0 1=Ioc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_sub_left volume (1:ℝ)).restrict_preimage
    (measurableSet_Ico (a:=0) (b:=1))
  rw [e,←Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact h

def frameMirror (q : FrameSpace) : FrameSpace := (-q.1,1-q.2.1,q.2.2)

def frameReverse (q : FrameSpace) : FrameSpace := (-q.1,q.2.1,1-q.2.2.1,1-q.2.2.2)

private theorem normal_neg_preserving : MeasurePreserving Neg.neg waveHaar waveHaar := by
  unfold waveHaar
  exact Measure.measurePreserving_neg _

theorem frame_mirror_preserving : MeasurePreserving frameMirror frameLaw frameLaw :=
  normal_neg_preserving.prod (turn_reflection_preserving.prod (MeasurePreserving.id _))

theorem frame_reverse_preserving : MeasurePreserving frameReverse frameLaw frameLaw :=
  normal_neg_preserving.prod ((MeasurePreserving.id _).prod
    (turn_reflection_preserving.prod turn_reflection_preserving))

def mirrorClass : SymbolSpace →ₗᵢ[ℂ] SymbolSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ frameMirror frame_mirror_preserving

def reverseClass : SymbolSpace →ₗᵢ[ℂ] SymbolSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ frameReverse frame_reverse_preserving

def oddClass (a : SymbolSpace) := (1/2:ℂ) • (a-mirrorClass a)

theorem odd_class_cont : Continuous oddClass := by
  unfold oddClass
  exact continuous_const.smul (continuous_id.sub mirrorClass.continuous)

theorem reverse_class_ae (a : C(PacketPoint,ℂ)) :
    (reverseClass (symbolClass a) : FrameSpace → ℂ)=ᵐ[frameLaw]
      (fun q => a (reverseWave (framePoint q))) := by
  refine (Lp.coeFn_compMeasurePreserving _ frame_reverse_preserving).trans ?_
  filter_upwards [frame_reverse_preserving.quasiMeasurePreserving.ae (symbol_class_ae a)] with q h
  simpa only [Function.comp_apply,framePoint,frameReverse,reverseWave,unit_angle_reverse] using h

def reflectedSymbol (a : C(PacketPoint,ℂ)) : C(PacketPoint,ℂ) :=
  ⟨a ∘ reflectWave,a.continuous.comp (by unfold reflectWave; fun_prop)⟩

theorem mirror_class_eq (a : C(PacketPoint,ℂ)) :
    mirrorClass (symbolClass a)=symbolClass (reflectedSymbol a) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ frame_mirror_preserving).trans ?_
  filter_upwards [frame_mirror_preserving.quasiMeasurePreserving.ae (symbol_class_ae a),
    symbol_class_ae (reflectedSymbol a)] with q h e
  exact h.trans e.symm

end
end SlabHeat3D
