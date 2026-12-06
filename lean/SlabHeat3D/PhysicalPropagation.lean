import SlabHeat3D.PhysicalFlightBounds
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
local notation "K" => (fun n => physicalHartree n (m n) hν unitSpring (he n) (hs n))
include scale hy hz hg hk hx hb

theorem physical_flight_cost_limit (hT : 0≤T) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) :
    Tendsto (fun n => flightCost (U n) (K n) (P n) (p n) J (T*n)) atTop (𝓝 0) := by
  have a := physical_initial_image hν he hs scale p hy hz g hg s k hx hb J
  have r := physical_forcing_limit hν hT he hs scale p hy hz hx hb g hg s hk J stop
  have z := a.add r
  rw [add_zero] at z
  exact z

/-- R6, last sentence of §2. Both errors tend to zero on the entire
microscopic interval, including all impact times. The second integral
sums the momenta at both faces before taking the square root. -/
theorem physical_propagation_limit (hT : 0≤T) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) :
    Tendsto (fun n => sSup ((fun t => cLength (flightError (U n) (P n) (p n) J t)) ''
      Set.Icc 0 (T*n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt (∫ t in Set.Icc 0 (T*n),
      cLength (fun o => flightError (U n) (P n) (p n) J t (faceIndex o))^2)) atTop (𝓝 0) := by
  have a := physical_flight_cost_limit hν he hs scale p hy hz g hg s hk hx hb hT J stop
  have r (n : ℕ) := physical_flight_bounds (n:=n) hν (he n) (hs n) (p n) s k (b n) g hg J
    (show 0≤T*n by positivity)
  constructor
  · refine squeeze_zero (fun n => Real.sSup_nonneg ?_) (fun n => csSup_le ?_ ?_) a
    · rintro _ ⟨t,_,rfl⟩
      exact coeff_nonneg _
    · exact (Set.nonempty_Icc.mpr (show 0≤T*n by positivity)).image _
    · rintro _ ⟨t,ht,rfl⟩
      exact (r n).1 t ht
  · have v := a.const_mul (Real.sqrt (1/2))
    rw [mul_zero] at v
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (r n).2) v

end
end SlabHeat3D
