import SlabHeat3D.PhysicalPropagation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem later_stop {v L T : ℝ} (h : v*T<L) : ∃ B,T<B ∧ v*B<L := by
  by_cases p : 0<v
  · obtain ⟨B,b,c⟩ := exists_between ((lt_div_iff₀' p).mpr h)
    exact ⟨B,b,(lt_div_iff₀' p).mp c⟩
  · exact ⟨T+1,by linarith,by rw [mul_add,mul_one]; linarith⟩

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
include scale hy hz hg hk hx hb

/-- First passage in the proof of R6 (49). The exact evolution of the
original input is a single reflected packet with the slab's own phase.
Observation times can move with the slab, as needed on the return leg. -/
theorem physical_forward_image {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤t n) (j : ℕ)
    (gap : rayGap D X T s k j ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => cLength (slabEvolution (U n) (t n) (flightInput (P n) (p n))-
      reflectedEnergy (P n) (p n) j (t n))) atTop (𝓝 0) := by
  have hT : 0≤T := ge_of_tendsto ht (hf.mono fun n hn => div_nonneg hn (Nat.cast_nonneg n))
  obtain ⟨B,hB,stop⟩ := later_stop (sub_pos.mp gap.1)
  have pos := hT.trans hB.le
  have a := physical_flight_cost_limit hν he hs scale p hy hz g hg s hk hx hb pos j stop
  have v := physical_reflected_image hν he hs scale p hy hz g hg s k hb ht hf (le_refl j) gap
  have z := a.add v
  rw [add_zero] at z
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ z
  filter_upwards [hf,ht.eventually (gt_mem_nhds hB),eventually_gt_atTop 0] with n hn en np
  have time : t n ∈ Set.Icc 0 (B*n) :=
    ⟨hn,((div_lt_iff₀ (show (0:ℝ)<n by positivity)).mp en).le⟩
  have e := (physical_flight_bounds (n:=n) hν (he n) (hs n) (p n) s k (b n) g hg j
    (show 0≤B*n by positivity)).1 (t n) time
  have r := coeff_add (flightError (U n) (P n) (p n) j (t n))
    (flightEnergy (U n) (P n) (p n) j (t n)-reflectedEnergy (P n) (p n) j (t n))
  rw [flightError,sub_add_sub_cancel] at r
  exact r.trans (add_le_add e le_rfl)

end
end SlabHeat3D
