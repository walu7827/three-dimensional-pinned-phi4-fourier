import SlabHeat3D.ReflectedCentreRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- Endpoint on leg j in the position coordinate X. Reflection acts
on the normal carrier alone. The negative branch is read afterwards. -/
def rayEndpoint (d X T : ℝ) (s : Bool) (k : ℝ) (j : ℕ) (y z : WaveCircle) : PacketPoint :=
  (rayPosition d X T s k j,(((-1:ℝ)^j*k:ℝ):WaveCircle),y,z)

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
local notation "R" => (wallReflectivity D k)^j
include scale hy hz hb ht hf gap
local notation "endPt" => rayEndpoint D X T s k j y z
local notation "v" => (fun n => flightInput (P n) (p n))
local notation "w" => (fun n => slabEvolution (U n) (t n) (v n))

include hk

/-- R13 immediately after (113), on the single outgoing image. The
energy factor is obtained only on return. No wall amplitude is inverted. -/
theorem physical_endpoint_read (hn : (∫ x,‖g x‖^2)=1) (H : ScalarPolynomialData) :
    Tendsto (fun n => cLength (packetResidual (oddTranslation H)
      (translationValue H endPt s) (reflectedEnergy (P n) (p n) j (t n)))) atTop (𝓝 0) := by
  have c := physical_return_center hν he hs scale p hy hz g s hb ht hf j gap
  have a := translation_centre_read H (returnEnvelope j g) (return_envelope_unit j hn)
    (ray_position_interior gap) c hy hz s ((-1)^j*k)
  have b := (physical_leg_weight (b:=b) (t:=t) hν he hs scale p hy hz g s hk j).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at b
  have e := b.mul a
  rw [mul_zero] at e
  simp_rw [reflected_centre,residual_scale,coeff_smul]
  exact e

include hx hg in
/-- Transfer the endpoint reading to the actual propagated input by
(47)–(48) and the size-independent bound for this fixed polynomial. -/
theorem physical_forward_read (hn : (∫ x,‖g x‖^2)=1) (H : ScalarPolynomialData) :
    Tendsto (fun n => cLength (packetResidual (oddTranslation H)
      (translationValue H endPt s) (w n))) atTop (𝓝 0) := by
  obtain ⟨C,_,c⟩ := translation_bound H
  have e := physical_forward_image hν he hs scale p hy hz g hg s hk hx hb ht hf j gap
  exact (residual_close (A := fun n => oddTranslation (n:=n) (M:=m n) H)
    (Eventually.of_forall fun n => c n (m n)) _ e).mpr
      (physical_endpoint_read hν he hs scale p hy hz g s hk hb ht hf j gap hn H)

end
end SlabHeat3D
