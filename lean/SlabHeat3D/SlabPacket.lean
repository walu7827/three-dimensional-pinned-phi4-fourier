import SlabHeat3D.PacketFactors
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

/-- The cyclic difference is taken in Fin (n+1). The carrier uses
the physical layer r, as in the frame following R6 (51). -/
def normalPacket (u : N → ℂ) (b : N) (k : WaveCircle) (r : N) :=
  u (r-b)*fourier (r.val:ℤ) k

def packetSite : J → Site n M := Sum.elim id id
def packetMomentum : J → Bool := Sum.elim (fun _ => false) (fun _ => true)

def slabPacket (u : N → ℂ) (z : Ω) (a : J) :=
  normalPacket u z.1.1 z.2 (packetSite a).1 *
    (transverseWave z.1.2.1 (packetSite a).2 * energyPolar z.1.2.2 (packetMomentum a))

theorem packet_continuous (u : N → ℂ) (a : J) : Continuous (fun z : Ω => slabPacket u z a) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  unfold slabPacket normalPacket
  fun_prop

theorem normal_packet_pair (hu : cMass u=1) (r l : N) :
    (∑ b,∫ k,normalPacket u b k r*conj (normalPacket u b k l) ∂waveHaar)=
      if r=l then 1 else 0 := by
  have h (b : N) (k : WaveCircle) :
      normalPacket u b k r*conj (normalPacket u b k l)=
        (u (r-b)*conj (u (l-b)))*(fourier (r.val:ℤ) k*conj (fourier (l.val:ℤ) k)) := by
    rw [normalPacket,normalPacket,map_mul]; ring
  simp_rw [h,integral_const_mul,normal_haar_pair]
  split
  · rename_i eq
    subst l
    simp only [mul_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_sum]
    rw [show (∑ b,‖u (r-b)‖^2)=cMass u from
      (Equiv.subLeft r).sum_comp (fun b => ‖u b‖^2),hu,Complex.ofReal_one]
  · simp

theorem packet_mem {f : Ω → ℂ} (h : Continuous f) {p : ℝ≥0∞} : MemLp f p μ :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Exact identity resolution at every slab size. No non-grazing
restriction or packet limit is used in the frame calculation. -/
theorem slab_packet_identity (hu : cMass u=1) (a d : J) :
    (∫ z,slabPacket u z a*conj (slabPacket u z d) ∂μ)=if a=d then 1 else 0 := by
  let r := packetSite a
  let l := packetSite d
  let A := fun b k => normalPacket u b k r.1*conj (normalPacket u b k l.1)
  let C := fun p => transverseWave p r.2*conj (transverseWave p l.2)
  let E := fun s => energyPolar s (packetMomentum a)*conj (energyPolar s (packetMomentum d))
  have i : Integrable (fun z : Ω => slabPacket u z a*conj (slabPacket u z d)) μ :=
    (packet_mem (p:=2) ((packet_continuous u a).mul
      (Complex.continuous_conj.comp (packet_continuous u d)))).integrable (by norm_num)
  have e (b : N) (p : Face M) (s : Bool) (k : WaveCircle) :
      slabPacket u ((b,p,s),k) a*conj (slabPacket u ((b,p,s),k) d)=A b k*(C p*E s) := by
    simp only [slabPacket,map_mul,A,C,E,r,l]; ring
  unfold packetMeasure at i ⊢
  rw [integral_prod _ i,integral_count,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=Face M) (α₂:=Bool),e,integral_mul_const,←mul_sum,←sum_mul]
  unfold A C E
  rw [normal_packet_pair hu,transverse_pair,polar_pair]
  cases a <;> cases d <;> simp [r,l,packetSite,packetMomentum,Prod.ext_iff,mul_ite] <;> split_ifs <;> grind

end
end SlabHeat3D
