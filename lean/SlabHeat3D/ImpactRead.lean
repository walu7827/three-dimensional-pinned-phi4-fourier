import SlabHeat3D.ImpactMass
import SlabHeat3D.SignedRead
import SlabHeat3D.RestrictedFaceBound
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
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))
variable (hT : 0≤T) (J : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k J ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hw : ImpactWindows (limitingNormalMass ν y z) X T s k J ρ)
include scale hy hz hg hk hx hb hT gap hw
/-- R6 immediately before (50), at vector strength. The frequency may
vary with the board. Only the opposite trace is discarded at a hit. -/
theorem physical_impact_reads (ξ : ℕ → ℝ) :
    Tendsto (fun n => cLength (signedRead (U n) (x n) (ξ n) (outsideImpacts n T ρ τ J)))
      atTop (𝓝 0) ∧
    ∀ i<J,Tendsto (fun n => cLength (signedRead (U n) (x n) (ξ n) (impactInterval n (τ i) ρ)-
      impactSign (imageWall (firstWall s k) i) •
        bothRead (U n) (x n) (portPhase (ξ n)) (impactInterval n (τ i) ρ))) atTop (𝓝 0) := by
  have mass := physical_impact_masses hν he hs scale p hy hz g hg s hk hx hb hT J gap hw
  have small (v : Bool) (S : ℕ → Set ℝ) (ms : ∀ n,MeasurableSet (S n))
      (ha : ∀ n,S n ⊆ Set.Icc 0 (T*n))
      (a : Tendsto (fun n => ∫ t in S n,cLength (faceSignal (U n) (x n) v t)^2) atTop (𝓝 0)) :
      Tendsto (fun n => cLength (faceAction (U n) (x n) v (portPhase (ξ n)) (S n))) atTop (𝓝 0) := by
    have u := a.sqrt.const_mul (1*Real.sqrt (1/2))
    rw [Real.sqrt_zero,mul_zero] at u
    exact squeeze_zero (fun _ => coeff_nonneg _) (fun n =>
      face_action_bound hν (he n) (hs n) (x n) v (mul_nonneg hT (Nat.cast_nonneg n))
        (ms n) (ha n) (port_phase_cont _) zero_le_one (fun t _ => (port_phase_unit _ t).le)) u
  constructor
  · have a (n : ℕ) : outsideImpacts n T ρ τ J ⊆ Set.Icc 0 (T*n) := fun _ ht => ht.1
    have u (v : Bool) := small v _ (fun _ => outside_measurable _ _ _ _ _) a (mass.1 v)
    have w := (u false).add (u true)
    rw [add_zero] at w
    refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) w
    rw [signed_read_split _ _ _ (a n)]
    exact coeff_sub _ _
  · intro i hi
    have u := (small _ _ (fun _ => measurableSet_Icc) (hw.subset hi) (mass.2 i hi)).const_mul 2
    rw [mul_zero] at u
    exact u.congr fun n => (signed_read_error _ _ _ (hw.subset hi n) _).symm

end
end SlabHeat3D
