import SlabHeat3D.FrequencyPacketRead
import SlabHeat3D.SourceResponseTest
import SlabHeat3D.PhysicalPacketClass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

/-- The two branches, cell averages, real version and mirror projection
are the existing packet map, applied to the joint dX dk class. -/
def responseMatrix (u : N → ℂ) : H →ₗ[ℂ] (J → J → ℂ) where
  toFun f := packetHessianL2 u (bareFrameClass f)
  map_add' := by
    intro f g
    funext i j
    simp only [packetHessianL2,map_add,Pi.add_apply]
    rfl
  map_smul' := by
    intro z f
    funext i j
    simp only [packetHessianL2,map_smul,Pi.smul_apply,RingHom.id_apply]
    rfl

theorem response_matrix_bound {u : N → ℂ} (hu : cMass u=1) (f : H) :
    hsDistance (responseMatrix (M:=M) u f) 0≤Real.sqrt 2*‖f‖ := by
  have b := Real.sqrt_le_sqrt (packet_L2_difference (M:=M) hu (bareFrameClass f) 0)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (norm_nonneg _),sub_zero,
    bareFrameClass.norm_map] at b
  simpa only [hsDistance,responseMatrix,LinearMap.coe_mk,AddHom.coe_mk,
    packetHessianL2,map_zero,Pi.zero_apply] using b

/-- (106) before Riesz representation. The input is complex linear. -/
def responseForm (hl : 0<ℓ) (u : N → ℂ) {b : ℝ} (hb : 0≤b) : H →ₗ[ℂ] ℂ where
  toFun f := responseAtTest ν e ℓ (fourthWick W (responseMatrix u f)) b
  map_add' := by
    intro f g
    let Q := fun h => fourthWick W (responseMatrix u h)
    have m (h) := temperate_complex_mem p zero_le_one he
      (energy_tensor_growth W (referenceGibbs W) (halfSlots (responseMatrix u h)))
    have a : Q (f+g)-Q g=Q f := by
      unfold Q
      rw [map_add,fourth_wick_add,add_sub_cancel_right]
    have d : sourceRead ν 1 e (n*b/ℓ) 0 (Q (f+g)-Q g)=
        sourceRead ν 1 e (n*b/ℓ) 0 (Q (f+g))-sourceRead ν 1 e (n*b/ℓ) 0 (Q g) :=
      source_read_sub p zero_le_one he hn 0 (by positivity) (m _) (m _)
    rw [a] at d
    exact sub_eq_iff_eq_add.mp d.symm
  map_smul' := by
    intro z f
    rw [map_smul,fourth_wick_scale,responseAtTest,source_read_smul]
    rfl

theorem response_form_zero (hl : 0<ℓ) (u : N → ℂ) (f : H) :
    responseForm (M:=M) p he s hn hl u (le_refl 0) f=0 := by
  change sourceRead ν 1 e (n*(0:ℝ)/ℓ) 0 (fourthWick W (responseMatrix u f))=0
  simp [sourceRead,oscillatorySource]

end
end SlabHeat3D
