import SlabHeat3D.ImagePotential
import SlabHeat3D.ReflectedEnergy
import SlabHeat3D.HartreeEnergyRoot
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "ds" => (fun n => slabBulkMass hν (he n) (hs n) n (m n) (p n))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
include scale hy hz hg

variable {b t : ℕ → ℝ}
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)

/-- R6 immediately after (47). In energy coordinates the constructed train
is a single mirrored packet up to vanishing error between successive hits.
The exact slab frequency still enters its phase, velocity and amplitude. -/
theorem physical_reflected_image (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (ht : Tendsto (fun n => t n/n) atTop (𝓝 T)) (hf : ∀ᶠ n in atTop,0≤t n)
    {j J : ℕ} (hj : j≤J) (gap : rayGap D X T s k j ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => cLength (flightEnergy (U n) (P n) (p n) J (t n)-
      reflectedEnergy (P n) (p n) j (t n))) atTop (𝓝 0) := by
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have a : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' dm fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  have h : InteriorRay ds b t s k j D X T := ⟨a,dm,hb,ht,hf,gap⟩
  have e := h.stiffness_rows g hg hj _ (physical_potential_scale hν he hs scale m)
  have c : Continuous (fun d => bandFrequency d k) := by unfold bandFrequency; fun_prop
  have w := (c.tendsto D).comp dm
  have r := e.div w (band_frequency_pos a k).ne'
  rw [zero_div] at r
  have pos (n : ℕ) : 0<(P n).d := slab_flight_pos hν (he n) (hs n) (p n) s k (b n) g
  have root : Tendsto (fun n =>
      let q := siteFlight (P n) (p n) J 0 (t n)
      cLength (complexStiffness (U n) *ᵥ q-(bandFrequency (ds n) k:ℂ) • q)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) r
    have wp := band_frequency_pos (pos n) k
    apply (le_div_iff₀ wp).mpr
    rw [mul_comm]
    have z := image_stiffness_action (n:=n) hν (he n) (hs n) (p n) s k (b n) g hg J (t n)
    dsimp only at z
    have v := packet_square_root_bound
      (physical_energy_root_posDef (n:=n) (M:=m n) hν unitSpring (he n) (hs n)).posSemidef
      (physical_energy_root_square hν unitSpring (he n) (hs n)) wp
      (siteFlight (P n) (p n) J 0 (t n))
    rw [z,flight_lift_length] at v
    exact v
  have z := (root.add (w.mul (h.single_image g hg hj 0 p))).add (h.single_image g hg hj 1 p)
  simp only [mul_zero,zero_add] at z
  exact squeeze_zero (fun _ => coeff_nonneg _)
    (fun n => flight_energy_error (pos n) (U n) (p n) J j (t n)) z

/-- The real centre also covers the return trip in R6 (49). -/
theorem physical_initial_image (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/n) atTop (𝓝 X)) (J : ℕ) :
    Tendsto (fun n => cLength (flightEnergy (U n) (P n) (p n) J 0-
      polarLift (p n) s (fun r : Fin (n+1) => openPacket g n (b n) r*
        Complex.exp (((r.val:ℂ)-b n)*k*I)))) atTop (𝓝 0) := by
  have gap : rayGap D X 0 s k 0 ∈ Set.Ioo (0:ℝ) 1 := by
    unfold rayGap firstSpan
    split <;> simp only [Nat.cast_zero,add_zero,mul_zero,sub_zero,Set.mem_Ioo] <;>
      constructor <;> linarith [hx.1,hx.2]
  have z := physical_reflected_image hν he hs scale p hy hz g hg s k hb
    (t:=fun _ => 0) (by simpa only [zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
    (Eventually.of_forall fun _ => le_rfl) (Nat.zero_le J) gap
  simp_rw [reflected_initial] at z
  exact z

end
end SlabHeat3D
