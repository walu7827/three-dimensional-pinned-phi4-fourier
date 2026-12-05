import SlabHeat3D.MovingCentreRow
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

/-- The endpoint vector with the carrier referred to its real centre. -/
def centredPolar (g : 𝓢(ℝ,ℂ)) (b : ℝ) (p : Face M) (s : Bool) (k : ℝ) : J → ℂ :=
  polarLift p s (fun r => openPacket g n b r*
    Complex.exp (((r.val:ℂ)-b)*k*Complex.I))

private theorem centre_frame_error (g : 𝓢(ℝ,ℂ)) (b : ℝ) (a : N)
    (p : Face M) (s : Bool) (k : ℝ) :
    cLength (slabPacket (wrappedWindow g n) ((a,p,s),(k:WaveCircle))-
      Complex.exp (((b*k:ℝ):ℂ)*Complex.I) • centredPolar g b p s k)=
    cLength ((fun r => wrappedWindow g n (r-a))-openPacket g n b) := by
  let q := fun r : N => fourier (r.val:ℤ) (k:WaveCircle)
  rw [←packet_phase_length _ _ q (fun _ => Circle.norm_coe _),←polar_lift_length p s]
  congr 1
  funext i
  have e (r : N) : Complex.exp (((b*k:ℝ):ℂ)*Complex.I)*
      Complex.exp (((r.val:ℂ)-b)*k*Complex.I)=q r := by
    rw [←Complex.exp_add,show q r=_ from normal_carrier r k,Complex.ofReal_mul]
    congr 1
    ring
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,slabPacket,normalPacket,centredPolar,polarLift]
  specialize e (packetSite i).1
  unfold q at e ⊢
  rw [←e]
  ring

/-- No approximation of the rapidly oscillating centre phase. -/
theorem moving_centre_frame (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) {b : ℕ → ℝ} {a : ∀ n,Fin (n+1)}
    (ha : Tendsto (fun n : ℕ => ((a n).val:ℝ)/n) atTop (𝓝 X))
    (close : ∀ᶠ n in atTop,|b n-(a n).val|≤1)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] (p : ∀ n,Face (m n)) (s : Bool) (k : ℝ) :
    Tendsto (fun n => cLength (slabPacket (wrappedWindow g n) ((a n,p n,s),(k:WaveCircle))-
      Complex.exp (((b n*k:ℝ):ℂ)*Complex.I) • centredPolar g (b n) (p n) s k))
      atTop (𝓝 0) := by
  simp_rw [centre_frame_error]
  apply packet_error_trans _ (moving_envelope_error g close)
  simpa only [Int.cast_zero,add_zero] using interior_window g hg hx ha 0

end
end SlabHeat3D
