import SlabHeat3D.PacketNormBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

/-- Lift a two-component amplitude against the spatial part of the frame. -/
def spatialLift (p : Face M) (v : N → ℂ) (q : Bool → ℂ) (a : J) :=
  v (packetSite a).1*transverseWave p (packetSite a).2*q (packetMomentum a)

theorem spatial_lift_mass (p : Face M) (v : N → ℂ) (q : Bool → ℂ) :
    cMass (spatialLift p v q)=cMass v*cMass q := by
  have ht (a : Face M) : ‖transverseWave p a‖=1/(M:ℝ) := by
    simp [transverseWave,faceCharacter,AddChar.norm_apply]
  simp only [cMass,spatialLift,norm_mul,mul_pow,ht,Fintype.sum_sum_type,
    packetSite,packetMomentum,Sum.elim_inl,Sum.elim_inr,id_eq,Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,←mul_sum,←sum_mul,Fintype.sum_bool]
  push_cast
  have hm : (M:ℝ)≠0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

theorem spatial_component_length (p : Face M) (v : N → ℂ) (j : Bool) :
    cLength (spatialLift p v (fun i => if i=j then 1 else 0))=cLength v := by
  unfold cLength
  rw [spatial_lift_mass]
  simp [cMass,apply_ite]

/-- Apply a two-by-two matrix only to the polarization of the packet. -/
def symbolPacket (u : N → ℂ) (z : Ω) (A : Bool → Bool → ℂ) : J → ℂ :=
  spatialLift z.1.2.1 (normalPacket u z.1.1 z.2)
    (fun i => ∑ j,A i j*energyPolar z.1.2.2 j)

theorem symbol_packet_mass {u : N → ℂ} (hu : cMass u=1) (z : Ω) (A : Bool → Bool → ℂ) :
    cMass (symbolPacket u z A)=∑ i,‖∑ j,A i j*energyPolar z.1.2.2 j‖^2 := by
  rw [symbolPacket,spatial_lift_mass,←c_length_sq,packet_normal_unit hu,one_pow,one_mul]
  rfl

end
end SlabHeat3D
