import SlabHeat3D.SymbolAlgebra
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- R12's dX dk in the coordinates already used by the exact frame
integral. The two transverse arguments are turns, the normal one radians. -/
abbrev SymbolSpace := Lp ℂ 2 frameLaw

theorem frame_symbol_mem (f : C(PacketPoint,ℂ)) : MemLp (f ∘ framePoint) 2 frameLaw := by
  obtain ⟨C,h⟩ := packet_symbol_bounded f.continuous
  refine MemLp.of_bound (Continuous.aestronglyMeasurable ?_) C ?_
  · exact f.continuous.comp (by unfold framePoint; fun_prop)
  · filter_upwards [frame_interior] with q hq
    exact h (framePoint q) (Ioo_subset_Icc_self hq.1)

def symbolClass : C(PacketPoint,ℂ) →ₗ[ℂ] SymbolSpace where
  toFun f := (frame_symbol_mem f).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [(frame_symbol_mem (f+g)).coeFn_toLp,
      Lp.coeFn_add ((frame_symbol_mem f).toLp _) ((frame_symbol_mem g).toLp _),
      (frame_symbol_mem f).coeFn_toLp,(frame_symbol_mem g).coeFn_toLp] with x a b c d
    exact a.trans (b.trans (congrArg₂ (·+·) c d)).symm
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [(frame_symbol_mem (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((frame_symbol_mem f).toLp _),(frame_symbol_mem f).coeFn_toLp] with x a b d
    exact a.trans (b.trans (congrArg (c • ·) d)).symm

theorem symbol_class_ae (f : C(PacketPoint,ℂ)) :
    (symbolClass f : FrameSpace → ℂ)=ᵐ[frameLaw] f ∘ framePoint :=
  (frame_symbol_mem f).coeFn_toLp

theorem symbol_class_energy (f : C(PacketPoint,ℂ)) : ‖symbolClass f‖^2=symbolEnergy f := by
  have i := (memLp_two_iff_integrable_sq_norm (frame_symbol_mem f).aestronglyMeasurable).mp
    (frame_symbol_mem f)
  have h : ‖symbolClass f‖^2=∫ q,‖f (framePoint q)‖^2 ∂frameLaw := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [symbol_class_ae f] with q e
    rw [e,real_inner_self_eq_norm_sq]
    rfl
  exact h.trans (frame_iterated_integral i)

def polynomialClass {ι : Type*} [Fintype ι] (T : ι → ScalarMode) : SymbolSpace :=
  symbolClass ⟨scalarPolynomial T,scalar_polynomial_cont T⟩

end
end SlabHeat3D
