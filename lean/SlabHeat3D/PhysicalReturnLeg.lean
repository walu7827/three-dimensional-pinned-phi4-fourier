import SlabHeat3D.ReturnPhase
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
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
variable {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤t n) (j : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k j ∈ Set.Ioo (0:ℝ) 1)
local notation "Q" => (fun n => returnFlight (P n) j (t n))
local notation "R" => (wallReflectivity D k)^j
include scale hy hz hb ht hf gap

theorem physical_return_center :
    Tendsto (fun n => flightCenter (P n) j (t n)/n) atTop (𝓝 (rayPosition D X T s k j)) := by
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have a : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' dm fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  have r : InteriorRay (fun n => (P n).d) b t s k j D X T := ⟨a,dm,hb,ht,hf,gap⟩
  exact r.center_limit g

include hx hg hk in
/-- Reapply the very same single-packet theorem at the moving centre,
with flipped polarization, mirrored envelope and the spatial carrier
left by the outward leg. -/
theorem physical_return_image :
    Tendsto (fun n => cLength (slabEvolution (U n) (t n) (flightInput (Q n) (p n))-
      reflectedEnergy (Q n) (p n) j (t n))) atTop (𝓝 0) := by
  have c := physical_return_center hν he hs scale p hy hz g s hb ht hf j gap
  have r : rayGap D (rayPosition D X T s k j) T (!s) ((-1)^j*k) j ∈ Set.Ioo (0:ℝ) 1 := by
    rw [return_gap _ _ _ _ hk]
    unfold firstSpan
    split
    · exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · exact hx
  exact physical_forward_image hν he hs scale p hy hz (returnEnvelope j g)
    (return_envelope_support j hg) (!s) (return_sine hk j)
    (ray_position_interior gap) c ht hf j r

theorem physical_return_unit (hn : (∫ x,‖g x‖^2)=1) :
    Tendsto (fun n => cLength (flightInput (Q n) (p n))) atTop (𝓝 1) := by
  have c := physical_return_center hν he hs scale p hy hz g s hb ht hf j gap
  simp_rw [flight_input_length]
  exact open_packet_length (returnEnvelope j g) (return_envelope_unit j hn)
    (ray_position_interior gap) (packet_center_ratio c)

end
end SlabHeat3D
