import SlabHeat3D.PhysicalImageEnergy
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
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
include scale hy hz hg

/-- Match the wrapped frame used in R13 (113) to the initial data of (46).
The scalar phase depends on the slab and is kept outside the whole train. -/
theorem frame_image_initial (hn : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ∀ n,Fin (n+1)} (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/n) atTop (𝓝 X))
    (J : ℕ) :
    Tendsto (fun n => cLength (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))-
      fourier ((b n).val:ℤ) (k:WaveCircle) •
        flightEnergy (U n) (slabFlight hν (he n) (hs n) (p n) s k (b n).val g) (p n) J 0))
      atTop (𝓝 0) := by
  let P := fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n).val g
  have a := frame_initial_limit g hn hx hb p s k
  have v := physical_initial_image hν he hs scale p hy hz g hg s k hx
    (b:=fun n => (b n).val) hb J
  simp only [Complex.ofReal_natCast] at v
  have z := a.add v
  rw [zero_add] at z
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) z
  let f := fourier ((b n).val:ℤ) (k:WaveCircle)
  let x := initialSlabPacket g (b n) (p n) s k
  let u := flightEnergy (U n) (P n) (p n) J 0
  let y := slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))
  have e := coeff_add (y-f • x) ((-f) • (u-x))
  rw [coeff_smul,norm_neg,show ‖f‖=1 from Circle.norm_coe _,one_mul,neg_smul,smul_sub,
    show y-f • x+ -(f • u-f • x)=y-f • u by abel] at e
  exact e

end
end SlabHeat3D
