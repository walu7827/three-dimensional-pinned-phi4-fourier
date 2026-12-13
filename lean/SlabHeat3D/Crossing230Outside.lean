import SlabHeat3D.Crossing230Matrix
import SlabHeat3D.ImpactMajorant
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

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

variable (hT : 0<T) (L : ℕ) (gap : rayGap (limitingNormalMass ν y z) X T s k L ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hw : ImpactWindows (limitingNormalMass ν y z) X T s k L ρ)
    {t : ℕ → ℝ} (time : Tendsto (fun n => t n/n) atTop (𝓝 T))
include scale hy hz hg hk hx hb hT gap time

include hw in
/-- Allow the kinetic stopping time divided by n to vary inside the
same open gap. Use the R6 propagation estimate up to a slightly later
fixed time that still precedes the next impact. -/
theorem outside230 :
    Tendsto (fun n => cLength (signedRead (U n) (x n) 0
      (outsideImpacts n (t n/n) ρ τ L))) atTop (𝓝 0) := by
  let S := fun n => outsideImpacts n (t n/n) ρ τ L
  have gt := sub_pos.mp gap.1
  obtain ⟨T',ht',u⟩ := exists_between ((lt_div_iff₀ hw.speed).mpr
    (show T*normalTravel D k<firstSpan (firstWall s k) X+L from by rwa [mul_comm]))
  have z := (hT.trans ht').le
  have stop : normalTravel D k*T'<firstSpan (firstWall s k) X+L := by
    rw [mul_comm]; exact (lt_div_iff₀ hw.speed).mp u
  have sub : ∀ᶠ n in atTop,S n ⊆ outsideImpacts n T' ρ τ L := by
    filter_upwards [time.eventually_lt_const ht'] with n j
    exact fun _ w => ⟨⟨w.1.1,w.1.2.trans
      (mul_le_mul_of_nonneg_right j.le (Nat.cast_nonneg n))⟩,w.2⟩
  have sub' (n) : S n ⊆ Set.Icc 0 ((t n/n)*n) := fun _ h => h.1
  have small (v : Bool) : Tendsto (fun n => cLength
      (faceAction (U n) (x n) v (portPhase 0) (S n))) atTop (𝓝 0) := by
    have l := physical_away_mass hν he hs scale p hy hz g hg s hk hx hb z L stop hw.width v S (by
      filter_upwards [sub,eventually_gt_atTop 0] with n a b
      exact ⟨outside_measurable _ _ _ _ _,fun _ h => outside_away b (a h) v⟩)
    have r := l.sqrt.const_mul (1*Real.sqrt (1/2))
    rw [Real.sqrt_zero,mul_zero] at r
    refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ r
    filter_upwards [time.eventually_const_lt hT] with n a
    exact face_action_bound hν (he n) (hs n) (x n) v (mul_nonneg a.le (Nat.cast_nonneg n))
      (outside_measurable _ _ _ _ _) (sub' n) (port_phase_cont _) zero_le_one
      (fun u _ => (port_phase_unit _ u).le)
  have e := (small false).add (small true)
  rw [add_zero] at e
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) e
  rw [signed_read_split _ _ _ (sub' n)]
  exact coeff_sub _ _

end
end SlabHeat3D
