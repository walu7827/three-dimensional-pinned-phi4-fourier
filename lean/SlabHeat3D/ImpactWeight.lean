import SlabHeat3D.IntervalLoss
import SlabHeat3D.ImpactSeries
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem fixed_ray_time (a : ℝ) :
    Tendsto (fun n : ℕ => a*n/(n:ℝ)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_div_cancel_right₀ a (by positivity : (n:ℝ)≠0)).symm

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
local notation "R" => wallReflectivity D k
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1

include hw in
/-- (44) on the j-th window and (49) on its two sides give half
the difference of consecutive surviving energies, in vector norm. -/
theorem physical_impact_weight (i : ℕ) (hi : i<J) :
    Tendsto (fun n => cLength (bothRead (U n) (x n) (fun _ => 1) (impactInterval n (τ i) ρ)-
      (((1-R)*R^i/2:ℝ):ℂ) • x n)) atTop (𝓝 0) := by
  obtain ⟨ha,_,ga,gb⟩ := hw.ends hi
  have ab : τ i-ρ≤τ i+ρ := by linarith [hw.width]
  let S := fun (a : ℝ) n => slabAdjoint (U n) (a*n) (slabEvolution (U n) (a*n) (x n))
  have side (a : ℝ) (ha : 0≤a) (j : ℕ) (gj : rayGap D X a s k j ∈ Set.Ioo (0:ℝ) 1) :
      Tendsto (fun n => cLength (S a n-((R^j:ℝ):ℂ) • x n)) atTop (𝓝 0) :=
    physical_round_trip (t:=fun n => a*n) hν he hs scale p hy hz g hg s hk hx hb
      (fixed_ray_time a) (Eventually.of_forall fun n => mul_nonneg ha (Nat.cast_nonneg n)) j gj hg1
  have u := ((side _ ha.le _ ga).add (side _ (ha.le.trans ab) _ gb)).const_mul ‖(1/2:ℂ)‖
  rw [add_zero,mul_zero] at u
  refine squeeze_zero (fun _ => coeff_nonneg _) (fun n => ?_) u
  rw [impactInterval,both_read_interval hν (he n) (hs n) (x n)
    (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg n))]
  let a := S (τ i-ρ) n
  let b' := S (τ i+ρ) n
  change cLength ((1/2:ℂ) • (a-b')-(((1-R)*R^i/2:ℝ):ℂ) • x n)≤_
  rw [show (1/2:ℂ) • (a-b')-(((1-R)*R^i/2:ℝ):ℂ) • x n=
        (1/2:ℂ) • ((a-((R^i:ℝ):ℂ) • x n)-(b'-((R^(i+1):ℝ):ℂ) • x n)) by
          push_cast
          rw [pow_succ]
          module,coeff_smul]
  exact mul_le_mul_of_nonneg_left (coeff_sub _ _) (norm_nonneg _)

end
end SlabHeat3D
