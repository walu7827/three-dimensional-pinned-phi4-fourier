import SlabHeat3D.ImpactWeight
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
local notation "R" => wallReflectivity D k
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1
include hT gap hw

/-- R6 (45) in one window. At fixed width the phase error survives
the board limit. Its bound tends to zero when the width shrinks. -/
theorem physical_impact_term (l q : ℝ) (i : ℕ) (hi : i<J) :
    ∃ err : ℕ → ℝ,Tendsto err atTop (𝓝 (|l/q| *(|ℓ| *ρ))) ∧
      ∀ᶠ n in atTop,cLength (signedRead (U n) (x n) (l*ε n^2/q) (impactInterval n (τ i) ρ)-
        impactTerm D X ℓ k l q s i • x n)≤err n := by
  obtain ⟨e,a,b'⟩ := physical_impact_freeze hν he hs scale p hy hz g hg s hk hx hb hT J gap hw hg1 l q i hi
  have w := physical_impact_weight hν he hs scale p hy hz g hg s hk hx hb J hw hg1 i hi
  let v := fun n => bothRead (U n) (x n) (fun _ => 1) (impactInterval n (τ i) ρ)
  let c : ℂ := (((1-R)*R^i/2:ℝ):ℂ)
  let u := impactFactor D X ℓ k l q s i
  refine ⟨fun n => e n+cLength (v n-c • x n),by simpa only [add_zero] using a.add w,?_⟩
  filter_upwards [b'] with n hn
  let y := signedRead (U n) (x n) (l*ε n^2/q) (impactInterval n (τ i) ρ)
  change cLength (y-(u*c) • x n)≤_
  rw [show y-(u*c) • x n=(y-u • v n)+u • (v n-c • x n) by
    rw [smul_sub,mul_smul]; abel]
  refine (coeff_add _ _).trans (add_le_add hn ?_)
  rw [coeff_smul,show ‖u‖=1 from impact_factor_norm _ _ _ _ _ _ _ _,one_mul]

end
end SlabHeat3D
