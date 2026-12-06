import SlabHeat3D.PhysicalEndpointRead
import SlabHeat3D.TransportedPacketAction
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

include hx hg hk

/-- R13 (113) before the frame integral. The adjoint sends the tested
packet back to the original input with exactly the energy weight R^j. -/
theorem physical_endpoint_return (hn : (∫ x,‖g x‖^2)=1) (H : ScalarPolynomialData) :
    Tendsto (fun n => cLength (packetResidual
      (transportedHessian (U n) (oddTranslation H) (t n))
      (((R:ℝ):ℂ)*translationValue H endPt s) (v n))) atTop (𝓝 0) := by
  have a := physical_forward_read hν he hs scale p hy hz g hg s hk hx hb ht hf j gap hn H
  have b' := physical_round_trip hν he hs scale p hy hz g hg s hk hx hb ht hf j gap hn
  have e := a.add (b'.const_mul ‖translationValue H endPt s‖)
  rw [mul_zero,add_zero] at e
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ e
  filter_upwards [hf] with n h
  exact transported_return_error hν (he n) (hs n) (oddTranslation H) h (v n)
    (translationValue H endPt s) ((R:ℝ):ℂ)

omit hb in
theorem endpoint_frame_read {a : ∀ n,Fin (n+1)}
    (ha : Tendsto (fun n : ℕ => ((a n).val:ℝ)/n) atTop (𝓝 X))
    (hn : (∫ x,‖g x‖^2)=1) (H : ScalarPolynomialData) :
    Tendsto (fun n => cLength (packetResidual
      (transportedHessian (U n) (oddTranslation H) (t n))
      (((R:ℝ):ℂ)*translationValue H endPt s)
      (slabPacket (wrappedWindow g n) ((a n,p n,s),(k:WaveCircle))))) atTop (𝓝 0) := by
  obtain ⟨C,cp,c⟩ := translation_bound H
  let A := fun n => transportedHessian (U n) (oddTranslation H) (t n)
  have bound : ∀ᶠ n in atTop,∀ u,cLength (fun i => ∑ j,A n i j*u j)≤C*cLength u :=
    hf.mono fun n h => transported_action_bound hν (he n) (hs n) cp (c n (m n)) h
  apply (residual_close bound _ (frame_initial_limit g hn hx ha p s k)).mpr
  simp_rw [residual_scale,coeff_smul,show ∀ i : ℤ,‖fourier i (k:WaveCircle)‖=1 from
    fun _ => Circle.norm_coe _,one_mul]
  have e := physical_endpoint_return hν he hs scale p hy hz g hg s hk hx
    (b := fun n => (a n).val) ha ht hf j gap hn H
  simp only [flightInput,slabFlight,Complex.ofReal_natCast] at e
  exact e

end
end SlabHeat3D
