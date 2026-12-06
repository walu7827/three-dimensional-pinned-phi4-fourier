import SlabHeat3D.BarePositionEnergy
import SlabHeat3D.PacketExtension
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

def bareFrameClass : H →ₗᵢ[ℂ] SymbolSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ framePoint frame_point_law

theorem bare_frame_difference (a : C(PacketPoint,ℂ)) {f : Fn} (d : MemLp f 2 μ) :
    ‖symbolClass a-bareFrameClass (d.toLp _)‖^2=
      ∫ q,‖a (framePoint q)-f (framePoint q)‖^2 ∂frameLaw := by
  have e : ⇑(bareFrameClass (d.toLp _)) =ᵐ[frameLaw] f ∘ framePoint :=
    (Lp.coeFn_compMeasurePreserving _ frame_point_law).trans
      (frame_point_law.quasiMeasurePreserving.ae d.coeFn_toLp)
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (symbolClass a) (bareFrameClass (d.toLp _)),
    symbol_class_ae a,e] with q b c g
  rw [b,Pi.sub_apply,c,g,real_inner_self_eq_norm_sq]
  rfl

/-- Use the very same Q_j as in the finite-board source comparison. -/
def bareFramePolar {κ : Type} [Fintype κ] (Q : κ → SlabMode) : C(PacketPoint,ℂ) :=
  ⟨barePolarRead (slabSymbol Q) true,bare_polar_cont (slab_symbol_continuous _) true⟩

theorem bare_frozen_frame {f : Fn} (d : MemLp (D ν L f) 2 μ)
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] {Q : ∀ j,κ j → SlabMode}
    (h : RayFrozenRead m ν L (branchMatrix f) Q) :
    Tendsto (fun j => symbolClass (bareFramePolar (Q j))) atTop
      (𝓝 (bareFrameClass (d.toLp _))) := by
  have t : Tendsto (fun j => ‖symbolClass (bareFramePolar (Q j))-bareFrameClass (d.toLp _)‖^2)
      atTop (𝓝 0) := by
    simp_rw [bare_frame_difference]
    exact h.2.2.2.2.1
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using t.sqrt

end
end SlabHeat3D
