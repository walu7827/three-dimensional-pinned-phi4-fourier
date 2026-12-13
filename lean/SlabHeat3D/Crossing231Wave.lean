import SlabHeat3D.Crossing231Amplitude
import SlabHeat3D.Crossing231Error
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology Matrix
open scoped ComplexConjugate SchwartzMap FourierTransform Matrix
variable {ν ℓ X : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (hg1 : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ∀ n,Fin (n+1)} (hb : Tendsto (fun n : ℕ => ((Fin.val (b n)):ℝ)/n) atTop (𝓝 X))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (Fin.val (b n)) g)
local notation "Ω" => (fun n => bandFrequency (slabBulkMass hν (he n) (hs n) n (m n) (p n)) k)
local notation "Z" => (fun n => slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle)))
local notation "A" => (fun n => fourier ((Fin.val (b n)):ℤ) (k:WaveCircle))
local notation "D" => limitingNormalMass ν y z
local notation "R" => (fun n => fun i : Site n (m n) => Z n (Sum.inl i))
local notation "Q" => (fun n => qRow229 (U n)⁻¹ *ᵥ Z n)

local notation "W" => (fun n => flightLift (p n) (normalPacket (wrappedWindow g n) (b n) (k:WaveCircle)))
local notation "ω" => bandFrequency D k
local notation "cq" => (energyPolar s false/(ω:ℂ))

theorem wave_part231 (n : ℕ) :
    R n=energyPolar s false • W n ∧
    pRow229 n (m n) *ᵥ Z n=energyPolar s true • W n := by
  rw [p_row229]
  constructor <;> funext i <;> simp only [slabPacket,packetSite,packetMomentum,
    Sum.elim_inl,Sum.elim_inr,id_eq,Pi.smul_apply,smul_eq_mul,flightLift] <;> ring

include hg1 in
theorem wave_norm231 : ∀ᶠ n in atTop,cLength (W n)=1 ∧ cMass (Z n)=1 := by
  filter_upwards [wrapped_unit g hg1] with n h
  exact ⟨(flight_lift_length _ _).trans (packet_normal_unit h _ _),packet_unit h _⟩

include scale hy hz hg hg1 hx hb in
theorem wave_limit231 :
    Tendsto (fun n => cLength (Q n-cq • W n)) atTop (𝓝 0) := by
  have a := amplitude231 hν he hs scale p hy hz g hg s k hg1 hx hb
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have hc : Continuous (fun u => bandFrequency u k) := by unfold bandFrequency; fun_prop
  have w := (hc.tendsto D).comp dm
  have d : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' dm fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  have hω := Complex.ofReal_ne_zero.mpr (band_frequency_pos d k).ne'
  have r := w.ofReal.inv₀ hω
  have e := (r.norm.mul a).add (((r.mul_const (energyPolar s false)).sub_const cq).norm)
  rw [mul_zero,zero_add,inv_mul_eq_div,sub_self,norm_zero] at e
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ e
  filter_upwards [wave_norm231 p g s k hg1 (b:=b)] with n h
  have ne : (Ω n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (band_frequency_pos
    (slab_flight_pos (n:=n) hν (he n) (hs n) (p n) s k (b n).val g) k).ne'
  have z := coeff_add ((Ω n:ℂ)⁻¹ • ((Ω n:ℂ) • Q n-R n))
    (((Ω n:ℂ)⁻¹*energyPolar s false-cq) • W n)
  rw [coeff_smul,coeff_smul,h.1,mul_one,smul_sub,inv_smul_smul₀ ne,
    sub_smul,SemigroupAction.mul_smul,←(wave_part231 p g s k (b:=b) n).1,sub_add_sub_cancel] at z
  exact z

end
end SlabHeat3D
