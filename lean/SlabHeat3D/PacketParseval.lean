import SlabHeat3D.SlabPacket
import SlabHeat3D.ClockPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle
local notation "μ" => packetMeasure n M
variable {u : Fin (n+1) → ℂ}

theorem packet_unit (hu : cMass u=1) (z : Ω) : cMass (slabPacket u z)=1 := by
  have hp (a : Bool) : ‖energyPolar z.1.2.2 a‖^2=(1:ℝ)/2 := by
    cases a <;> cases h : z.1.2.2 <;>
      simp [energyPolar,Real.sq_sqrt]
  have ht (a : Face M) : ‖transverseWave z.1.2.1 a‖=1/(M:ℝ) := by
    simp [transverseWave,faceCharacter,AddChar.norm_apply]
  have hk (r : N) : ‖fourier (r.val:ℤ) z.2‖=1 := Circle.norm_coe _
  have h (a : J) : ‖slabPacket u z a‖^2=
      ‖u ((packetSite a).1-z.1.1)‖^2*((1/(M:ℝ))^2*(1/2)) := by
    simp only [slabPacket,normalPacket,norm_mul,hk,ht,mul_one,mul_pow,hp]
  have r : (∑ i : N,‖u (i-z.1.1)‖^2)=1 :=
    ((Equiv.subRight z.1.1).sum_comp (fun b => ‖u b‖^2)).trans hu
  have hm : (M:ℝ)≠0 := by exact_mod_cast NeZero.ne M
  simp only [cMass,h,Fintype.sum_sum_type,packetSite,Sum.elim_inl,Sum.elim_inr,id_eq,
    Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,
    ←mul_sum,←sum_mul,r]
  push_cast
  field_simp
  ring

/-- Row action on a packet, with the conjugation on the dual row
when used in a Hermitian pairing. -/
def packetRow (u : N → ℂ) (x : J → ℂ) (z : Ω) := ∑ a,x a*slabPacket u z a

theorem packet_row_cont (u : N → ℂ) (x : J → ℂ) : Continuous (packetRow u x) :=
  continuous_finset_sum _ fun a _ => continuous_const.mul (packet_continuous u a)

theorem packet_parseval (hu : cMass u=1) (x : J → ℂ) :
    (∫ z,‖packetRow u x z‖^2 ∂μ)=cMass x := by
  have i (a b : J) : Integrable (fun z : Ω =>
      (x a*conj (x b))*(slabPacket u z a*conj (slabPacket u z b))) μ :=
    ((packet_mem (p:=2) ((packet_continuous u a).mul
      (Complex.continuous_conj.comp (packet_continuous u b)))).integrable (by norm_num)).const_mul _
  have e (z : Ω) : (‖packetRow u x z‖^2:ℝ)=Complex.normSq (packetRow u x z) :=
    Complex.sq_norm _
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [e,←Complex.mul_conj]
  simp only [packetRow,map_sum,map_mul,sum_mul_sum,
    mul_mul_mul_comm (x _) (slabPacket _ _ _) (conj (x _))]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))]
  rw [cMass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => i a b)]
  simp_rw [integral_const_mul,slab_packet_identity hu]
  simp [mul_ite,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- R6 after (51). Divide by the number of sites, summing both
polarizations in packetMeasure. -/
theorem packet_hs_average (hu : cMass u=1) (A : J → J → ℂ) :
    (∫ z,cMass (fun a => packetRow u (A a) z) ∂μ)/slabVolume n M=
      (∑ a,cMass (A a))/slabVolume n M := by
  have i (a : J) := (memLp_two_iff_integrable_sq_norm
    (packet_row_cont u (A a)).aestronglyMeasurable).mp (packet_mem (packet_row_cont u (A a)))
  unfold cMass
  rw [integral_finset_sum _ (fun a _ => i a)]
  simp_rw [packet_parseval hu]
  rfl

end
end SlabHeat3D
