import SlabHeat3D.Crossing231Uniform
import SlabHeat3D.Crossing231Position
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

include scale hy hz hg hg1 hx hb in
theorem frame_position231 :
    Tendsto (fun n => cLength (Q n-A n • siteFlight (P n) (p n) 0 0 0)) atTop (𝓝 0) := by
  have h := (frame_image_initial hν he hs scale p hy hz g hg s k hg1 hx hb 0).const_mul (1+1/ν)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) h
  have a := pos_length231 hν (he n) (hs n)
    (Z n-A n • flightEnergy (U n) (P n) (p n) 0 0)
  rw [mulVec_sub,mulVec_smul,q_flight231 _ (physical_energy_root_inverse hν zero_le_one (he n) (hs n)).1] at a
  exact a

include scale hy hz hg hx hb in
theorem frozen_position231 :
    Tendsto (fun n => cLength (siteFlight (P n) (p n) 0 0 0-
      flightLift (p n) (fun r : Fin (n+1) => frozenFlight (P n) 0 0 0 r.val))) atTop (𝓝 0) := by
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have a : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' dm fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  have gap : rayGap D X 0 s k 0 ∈ Set.Ioo (0:ℝ) 1 := by
    unfold rayGap firstSpan
    split <;> simp only [Nat.cast_zero,add_zero,mul_zero,sub_zero,Set.mem_Ioo] <;>
      constructor <;> linarith [hx.1,hx.2]
  have h : InteriorRay (fun n => (P n).d) (fun n => (Fin.val (b n))) (fun _ => 0) s k 0 D X 0 :=
    ⟨a,dm,hb,by simp,Eventually.of_forall fun _ => le_rfl,gap⟩
  exact h.single_image g hg le_rfl 0 p

include scale hy hz hg hg1 hx hb in
/-- The physical position amplitude in R25 (231), with the actual slab
frequency retained until the final scalar limit. -/
theorem amplitude231 :
    Tendsto (fun n => cLength ((Ω n:ℂ) • Q n-R n)) atTop (𝓝 0) := by
  have a := frame_position231 hν he hs scale p hy hz g hg s k hg1 hx hb
  have d := frozen_position231 hν he hs scale p hy hz g hg s k hx hb
  have j := frame_initial_limit g hg1 hx hb p s k
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have c : Continuous (fun u => bandFrequency u k) := by unfold bandFrequency; fun_prop
  have w := (c.tendsto D).comp dm
  have e := ((w.ofReal.norm.mul (a.add d)).add j)
  simp only [add_zero,mul_zero] at e
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) e
  let f := flightLift (p n) (fun r : Fin (n+1) => frozenFlight (P n) 0 0 0 r.val)
  let v := siteFlight (P n) (p n) 0 0 0
  have t := coeff_add (Q n-A n • v) (A n • (v-f))
  rw [coeff_smul,show ‖A n‖=1 from Circle.norm_coe _,one_mul,smul_sub,sub_add_sub_cancel] at t
  have r := restrict231 Sum.inl Sum.inl_injective
    (Z n-A n • initialSlabPacket g (b n) (p n) s k)
  have u : (fun i : Site n (m n) => initialSlabPacket g (b n) (p n) s k (Sum.inl i))=
      (Ω n:ℂ) • f := by
    have u := reflected_energy_parts
      (slab_flight_pos (n:=n) hν (he n) (hs n) (p n) s k (Fin.val (b n)) g) (p n) 0 0
    rw [reflected_initial] at u
    simpa only [slabFlight,Complex.ofReal_natCast] using
      congrArg (fun z => fun i : Site n (m n) => z (Sum.inl i)) u
  change cLength (R n-A n • (fun i => initialSlabPacket g (b n) (p n) s k (Sum.inl i)))≤_ at r
  rw [u,smul_comm] at r
  have h := coeff_sub ((Ω n:ℂ) • (Q n-A n • f)) (R n-(Ω n:ℂ) • A n • f)
  rw [coeff_smul,smul_sub,sub_sub_sub_cancel_right] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left t (norm_nonneg _)) r)

end
end SlabHeat3D
