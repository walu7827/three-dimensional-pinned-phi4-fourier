import SlabHeat3D.PhysicalAwayMass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem outside_measurable (n : ℕ) (T ρ : ℝ) (τ : ℕ → ℝ) (J : ℕ) :
    MeasurableSet (outsideImpacts n T ρ τ J) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

theorem ImpactWindows.subset {D X T k ρ : ℝ} {s : Bool} {J i : ℕ}
    (h : ImpactWindows D X T s k J ρ) (hi : i<J) (n : ℕ) :
    impactInterval n (impactTime D X s k i) ρ ⊆ Set.Icc 0 (T*n) :=
  fun _ ht => ⟨(mul_nonneg (h.ends hi).1.le (Nat.cast_nonneg n)).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_right (h.ends hi).2.1.le (Nat.cast_nonneg n))⟩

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

/-- R6 before (50). Both actual traces vanish outside the disjoint
windows. In each window the trace at the opposite face vanishes.
All integrals are in microscopic time, summed over the entire face. -/
theorem physical_impact_masses :
    (∀ v,Tendsto (fun n => ∫ t in outsideImpacts n T ρ τ J,
      cLength (faceSignal (U n) (x n) v t)^2) atTop (𝓝 0)) ∧
    (∀ i<J,Tendsto (fun n => ∫ t in impactInterval n (τ i) ρ,
      cLength (faceSignal (U n) (x n) (!(imageWall (firstWall s k) i)) t)^2) atTop (𝓝 0)) := by
  have stop := sub_pos.mp gap.1
  constructor
  · intro v
    apply physical_away_mass hν he hs scale p hy hz g hg s hk hx hb hT J stop hw.width
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨outside_measurable _ _ _ _ _,fun _ ht => outside_away hn ht v⟩
  · intro i hi
    apply physical_away_mass hν he hs scale p hy hz g hg s hk hx hb hT J stop hw.width
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨measurableSet_Icc,fun _ ht => hw.opposite_away hn hi ht⟩

end
end SlabHeat3D
