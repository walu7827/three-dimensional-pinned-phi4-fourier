import SlabHeat3D.ResponseVector
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

local notation "μ" => cellLaw.prod waveLaw

theorem response_test_mem (g : C(PacketPoint,ℂ)) : MemLp g 2 μ := by
  rw [←frame_point_law.map_eq,memLp_map_measure_iff g.continuous.aestronglyMeasurable
    frame_point_law.aemeasurable]
  exact frame_symbol_mem g

theorem response_packet_test {u : N → ℂ} (hu : cMass u=1)
    (g : C(PacketPoint,ℂ)) (hg : MirrorOddSymbol g) :
    fourthWick W (responseMatrix u ((response_test_mem g).toLp g))=packetTest W u g := by
  have eq : bareFrameClass ((response_test_mem g).toLp g)=symbolClass g := by
    apply Lp.ext
    have t : ⇑(bareFrameClass ((response_test_mem g).toLp g)) =ᵐ[frameLaw] g ∘ framePoint :=
      (Lp.coeFn_compMeasurePreserving _ frame_point_law).trans
        (frame_point_law.quasiMeasurePreserving.ae (response_test_mem g).coeFn_toLp)
    exact t.trans (symbol_class_ae g).symm
  change fourthWick W (packetHessianL2 u (bareFrameClass _))=_
  rw [eq,physical_packet_class hu g hg,fourthWick,harmonic_two_tensor p zero_le_one he s]
  rfl

/-- The left test of (116) now uses exactly the vector from (106).
The integral is written with the original continuous test. -/
theorem response_packet_pair (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    (g : C(PacketPoint,ℂ)) (hg : MirrorOddSymbol g) {b : ℝ} (hb : 0≤b) :
    responseAtTest ν e ℓ (packetTest W u g) b=
      ∫ x,g x*responseVector (M:=M) p he s hn hl hu b x ∂μ := by
  rw [←response_packet_test p he s hu g hg,←response_vector_pair p he s hn hl hu hb]
  apply integral_congr_ae
  filter_upwards [(response_test_mem g).coeFn_toLp] with x h
  rw [h]

end
end SlabHeat3D
