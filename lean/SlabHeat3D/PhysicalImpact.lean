import SlabHeat3D.ImpactRead
import SlabHeat3D.FreezeRead
import SlabHeat3D.ImpactPhase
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
/-- R6 before (50). q denotes the paper's record time τ, l its λ.
At hit i+1 freeze the sign and phase of (45). First send n to infinity
at fixed width. The remaining bound tends to zero with the width. -/
theorem physical_impact_freeze (hnorm : (∫ u,‖g u‖^2)=1) (l q : ℝ) (i : ℕ) (hi : i<J) :
    ∃ err : ℕ → ℝ,Tendsto err atTop (𝓝 (|l/q| *(|ℓ| *ρ))) ∧
      ∀ᶠ n in atTop,cLength (signedRead (U n) (x n) (l*ε n^2/q) (impactInterval n (τ i) ρ)-
        (impactSign (imageWall (firstWall s k) i)*portPhase (l/q) (ℓ*τ i)) •
          bothRead (U n) (x n) (fun _ => 1) (impactInterval n (τ i) ρ))≤err n := by
  let ξ := fun n => l*ε n^2/q
  let W := fun n => impactInterval n (τ i) ρ
  let η := impactSign (imageWall (firstWall s k) i)
  let c := portPhase (l/q) (ℓ*τ i)
  let L := fun n : ℕ => |l/q| *(T*|(n:ℝ)*ε n^2-ℓ|+|ℓ| *ρ)
  let a := fun n => signedRead (U n) (x n) (ξ n) (W n)
  let d := fun n => bothRead (U n) (x n) (portPhase (ξ n)) (W n)
  let f := fun n => bothRead (U n) (x n) (fun _ => 1) (W n)
  have u := (physical_impact_reads hν he hs scale p hy hz g hg s hk hx hb hT J gap hw ξ).2 i hi
  have v : Tendsto (fun n => cLength (x n)) atTop (𝓝 1) := by
    simp_rw [flight_input_length]
    exact open_packet_length g hnorm hx (packet_center_ratio hb)
  have w : Tendsto L atTop (𝓝 (|l/q| *(|ℓ| *ρ))) := by
    simpa only [sub_self,abs_zero,mul_zero,zero_add] using
      ((((scale.sub_const ℓ).abs.const_mul T).add_const (|ℓ| *ρ)).const_mul |l/q|)
  refine ⟨fun n => cLength (a n-η • d n)+L n*cLength (x n),?_,?_⟩
  · simpa only [mul_one,zero_add] using u.add (w.mul v)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change cLength (a n-(η*c) • f n)≤_
  rw [show a n-(η*c) • f n=(a n-η • d n)+η • (d n-c • f n) by
    rw [smul_sub,mul_smul]; abel]
  refine (coeff_add _ _).trans (add_le_add le_rfl ?_)
  have unit : ‖η‖=1 := by unfold η impactSign; split <;> simp
  rw [coeff_smul,unit,one_mul]
  have width := hw.width
  exact both_read_freeze hν (he n) (hs n) (x n) (mul_nonneg hT (Nat.cast_nonneg n))
    measurableSet_Icc (hw.subset hi n) (port_phase_cont _) c (by unfold L; positivity)
    (fun _ ht => impact_phase_bound hn ht (hw.subset hi n ht) l q (ε n) ℓ)

end
end SlabHeat3D
