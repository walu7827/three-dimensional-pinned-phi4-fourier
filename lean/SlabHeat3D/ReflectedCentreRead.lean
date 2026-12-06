import SlabHeat3D.MovingCentreFrame
import SlabHeat3D.TranslationRead
import SlabHeat3D.PhysicalRoundTrip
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

/-- The same finite translation matrix reads a packet centred between
rows. The scalar centre phase cancels only after taking the vector norm. -/
theorem translation_centre_read (H : ScalarPolynomialData) (g : 𝓢(ℝ,ℂ))
    (hg : (∫ x,‖g x‖^2)=1) {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ℕ → ℝ} (hb : Tendsto (fun n : ℕ => b n/n) atTop (𝓝 X))
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z)) (s : Bool) (k : ℝ) :
    Tendsto (fun n => cLength (packetResidual (oddTranslation (n:=n) H)
      (translationValue H (X,(k:WaveCircle),y,z) s) (centredPolar g (b n) (p n) s k)))
      atTop (𝓝 0) := by
  obtain ⟨a,ha,close⟩ := moving_centre_row hx hb
  obtain ⟨C,_,c⟩ := translation_bound H
  have e := moving_centre_frame g hg hx ha close p s k
  have v := (residual_close (A := fun n => oddTranslation (n:=n) (M:=m n) H)
    (Eventually.of_forall fun n => c n (m n)) (translationValue H (X,(k:WaveCircle),y,z) s) e).mp
      (translation_frame_read H g hg hx ha hy hz s (k:WaveCircle))
  simpa only [residual_scale,coeff_smul,Complex.norm_exp_ofReal_mul_I,one_mul] using v

/-- Undo the momentum flip in (49) before testing the outgoing packet.
The spatial carrier and the envelope reverse on odd legs. The outward
polarization s and the entire complex amplitude are retained. -/
theorem reflected_centre (P : FlightData n) (p : Face M) (j : ℕ) (t : ℝ) :
    reflectedEnergy P p j t=legAmplitude P j t •
      centredPolar (returnEnvelope j P.g) (flightCenter P j t) p P.s ((-1)^j*P.k) := by
  have inv (x : J → ℂ) : turnEnergy (turnEnergy x)=x := by
    funext a
    cases a <;> simp [turnEnergy,momentumSign]
  rw [←inv (reflectedEnergy _ _ _ _),turn_reflected_packet,turn_smul]
  congr 1
  funext a
  cases a <;> cases h : P.s <;>
    simp [turnEnergy,flightInput,returnFlight,centredPolar,polarLift,energyPolar,momentumSign,
      packetMomentum,h,neg_div]

end
end SlabHeat3D
