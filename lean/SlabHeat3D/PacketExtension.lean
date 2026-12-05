import SlabHeat3D.BulkHS
import SlabHeat3D.SymbolDensity
import SlabHeat3D.OddSymbolBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

local notation "E" => EuclideanSpace ℂ (J × J)

def continuousPacketMap (u : N → ℂ) : C(PacketPoint,ℂ) →ₗ[ℂ] E where
  toFun f := WithLp.toLp 2 (hsEntries (packetHessian u (oddSymbol f)))
  map_add' := by
    intro f h
    apply PiLp.ext
    intro p
    simpa only [one_smul,one_mul] using odd_packet_linear u f h 1 p.1 p.2
  map_smul' := by
    intro c f
    apply PiLp.ext
    intro p
    simpa only [add_zero,odd_packet_zero] using odd_packet_linear u f 0 c p.1 p.2

theorem continuous_packet_bound {u : N → ℂ} (hu : cMass u=1) (f : C(PacketPoint,ℂ)) :
    ‖continuousPacketMap (M:=M) u f‖≤Real.sqrt (2*slabVolume n M)*‖symbolClass f‖ := by
  have h := packet_hessian_hs (M:=M) hu (continuousOdd f).continuous
  rw [←symbol_class_energy,div_le_iff₀ slab_volume_pos,←hs_entries_mass] at h
  rw [EuclideanSpace.norm_eq]
  change cLength (hsEntries (packetHessian (M:=M) u (oddSymbol f)))≤_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [c_length_sq,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) slab_volume_pos.le)]
  have p := pow_le_pow_left₀ (norm_nonneg _) (odd_class_bound f) 2
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p
    (by norm_num : (0:ℝ)≤2)) slab_volume_pos.le).trans_eq (by ring))

/-- Continuous extension of the R12 construction, including the first
scalar odd projection. Applied to unit frames below. -/
def packetMapL2 (u : N → ℂ) : SymbolSpace →L[ℂ] E :=
  (continuousPacketMap u).extendOfNorm symbolClass

def packetHessianL2 (u : N → ℂ) (a : SymbolSpace) (i j : J) : ℂ :=
  packetMapL2 u a (i,j)

theorem packet_L2_continuous_input {u : N → ℂ} (hu : cMass u=1) (f : C(PacketPoint,ℂ)) :
    packetHessianL2 (M:=M) u (symbolClass f)=packetHessian u (oddSymbol f) := by
  have h : packetMapL2 (M:=M) u (symbolClass f)=continuousPacketMap u f :=
    LinearMap.extendOfNorm_eq symbol_class_dense ⟨_,continuous_packet_bound hu⟩ f
  funext i j
  exact congrArg (fun v : E => v (i,j)) h

theorem packet_L2_difference {u : N → ℂ} (hu : cMass u=1) (a b : SymbolSpace) :
    normalizedHSSq (fun i j => packetHessianL2 (M:=M) u a i j-packetHessianL2 u b i j)≤
      2*‖a-b‖^2 := by
  have h : ‖packetMapL2 (M:=M) u (a-b)‖≤Real.sqrt (2*slabVolume n M)*‖a-b‖ :=
    LinearMap.norm_extendOfNorm_apply_le symbol_class_dense _ (continuous_packet_bound hu) _
  rw [map_sub,EuclideanSpace.norm_eq] at h
  let D := fun i j => packetHessianL2 (M:=M) u a i j-packetHessianL2 u b i j
  change cLength (hsEntries D)≤_ at h
  have p := pow_le_pow_left₀ (coeff_nonneg _) h 2
  rw [c_length_sq,hs_entries_mass,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num)
    slab_volume_pos.le)] at p
  rw [normalizedHSSq,div_le_iff₀ slab_volume_pos]
  exact p.trans_eq (by ring)

end
end SlabHeat3D
