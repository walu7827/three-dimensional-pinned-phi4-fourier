import SlabHeat3D.NormalTranslation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable (g : 𝓢(ℝ, ℂ))

variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

def polarLift (p : Face M) (s : Bool) (v : N → ℂ) (a : J) :=
  v (packetSite a).1*(transverseWave p (packetSite a).2*energyPolar s (packetMomentum a))

theorem polar_lift_length (p : Face M) (s : Bool) (v : N → ℂ) :
    cLength (polarLift p s v)=cLength v := by
  have hp (a : Bool) : ‖energyPolar s a‖^2=(1:ℝ)/2 := by
    cases a <;> cases s <;> simp [energyPolar,Real.sq_sqrt]
  have ht (a : Face M) : ‖transverseWave p a‖=1/(M:ℝ) := by
    simp [transverseWave,faceCharacter,AddChar.norm_apply]
  unfold cLength cMass
  congr 1
  simp only [polarLift,norm_mul,mul_pow,hp,ht,Fintype.sum_sum_type,
    packetSite,Sum.elim_inl,Sum.elim_inr,id_eq,Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,←mul_sum,←sum_mul]
  push_cast
  have hm : (M:ℝ)≠0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

/-- R6 §2 initial vector, with the carrier referred to the centre b. -/
def initialSlabPacket (b : N) (p : Face M) (s : Bool) (k : ℝ) : J → ℂ :=
  polarLift p s (fun r => openPacket g n b.val r*
    Complex.exp (((r.val:ℂ)-b.val)*k*Complex.I))

theorem frame_initial_error (b : N) (p : Face M) (s : Bool) (k : ℝ) :
    cLength (slabPacket (wrappedWindow g n) ((b,p,s),(k:WaveCircle))-
      fourier (b.val:ℤ) (k:WaveCircle) • initialSlabPacket g b p s k)=
    cLength ((fun r => wrappedWindow g n (r-b))-openPacket g n b.val) := by
  let q := fun r : N => fourier (r.val:ℤ) (k:WaveCircle)
  rw [←packet_phase_length _ _ q (fun _ => Circle.norm_coe _),←polar_lift_length p s]
  congr 1
  funext a
  have e (r : N) : q b*Complex.exp (((r.val:ℂ)-b.val)*k*Complex.I)=q r := by
    unfold q
    rw [normal_carrier,normal_carrier,←Complex.exp_add]
    congr 1
    ring
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,slabPacket,normalPacket,initialSlabPacket,polarLift]
  specialize e (packetSite a).1
  unfold q at e ⊢
  rw [←e]
  ring

open Fin.CommRing
variable {b : ∀ n,Fin (n+1)} {X : ℝ}

/-- Full vector error for every moving interior centre, with the actual
transverse normalization and the harmless global phase displayed. -/
theorem frame_initial_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] (p : ∀ n,Face (m n)) (s : Bool) (k : ℝ) :
    Tendsto (fun n => cLength (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))-
      fourier ((b n).val:ℤ) (k:WaveCircle) • initialSlabPacket g (b n) (p n) s k))
      atTop (𝓝 0) := by
  simp_rw [frame_initial_error]
  simpa only [Int.cast_zero,add_zero] using interior_window g hg hx hb 0

end
end SlabHeat3D
