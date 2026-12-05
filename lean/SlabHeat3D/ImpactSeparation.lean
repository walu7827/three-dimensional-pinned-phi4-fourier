import SlabHeat3D.ImpactClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

variable {d b : ℕ → ℝ} {D X T k ρ : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (s : Bool) (hk : Real.sin k≠0) (g : 𝓢(ℝ,ℂ)) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) (hp : 0<ρ)
local notation "P" => (fun n => FlightData.mk (n:=n) (d n) s k (b n) g)
local notation "away" => (fun n => awayFromFace n T ρ (impactTime D X s k) (firstWall s k) J)
include hD hd hx hb hk stop hp

/-- R6 before (50). Every image is far from this face outside the
windows assigned to it. The two unpaired ends use the stopping gap. -/
theorem impact_separation :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ v t,t ∈ away n v → ∀ i≤J,
      δ*n≤|wallRow n v-flightCenter (P n) i t| := by
  obtain ⟨a,ha,u⟩ := unpaired_separation hD hd hx hb s k g J stop
  have w := normal_travel_pos hD hk
  let δ := min a (normalTravel D k/2*(ρ/2))
  have e : ∀ᶠ n in atTop,∀ i ∈ Finset.range J,
      |impactTime (d n) (b n/n) s k i-impactTime D X s k i|<ρ/2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    simpa only [Metric.mem_ball,Real.dist_eq] using (impact_time_limit hD hd hb s hk i).eventually
      (Metric.ball_mem_nhds _ (half_pos hp))
  refine ⟨δ,lt_min ha (mul_pos (half_pos w) (half_pos hp)),?_⟩
  filter_upwards [e,u,hd.eventually (lt_mem_nhds hD),eventually_gt_atTop 0,
    (normal_travel_limit hD hd k).eventually (lt_mem_nhds (half_lt_self w))]
    with n en un dn np vn
  intro v t ht i hi
  have np' : (0:ℝ)≤n := Nat.cast_nonneg _
  have small := mul_le_mul_of_nonneg_right (show δ≤a from min_le_left _ _) np'
  have front (l : ℕ) (hl : l<J) (hv : imageWall (firstWall s k) l=v) :
      δ*n≤|wallRow n v-flightCenter (P n) l t| := by
    have z := ht.2 l hl hv
    have q := en l (mem_range.mpr hl)
    have r := abs_sub_le (t/n) (impactTime (d n) (b n/n) s k l) (impactTime D X s k l)
    have y : ρ/2≤|t/n-impactTime (d n) (b n/n) s k l| := by linarith only [z,q,r]
    rw [←hv,show firstWall s k=(P n).wall from rfl,front_impact_distance (P n) np dn hk]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (mul_le_mul (le_of_lt vn) y (half_pos hp).le (normal_travel_pos dn hk).le)) np'
  by_cases hv : imageWall (firstWall s k) i=v
  · rcases hi.eq_or_lt with rfl|lt
    · rw [←hv]
      exact small.trans (un t ht.1).2
    · exact front i lt hv
  · have ev : v= !(imageWall (firstWall s k) i) := by
      revert hv
      cases v <;> cases imageWall (firstWall s k) i <;> simp
    cases i with
    | zero =>
      rw [ev,imageWall]
      exact small.trans (un t ht.1).1
    | succ l =>
      have a' : imageWall (firstWall s k) l=v := by simpa [imageWall] using ev.symm
      rw [ev,show firstWall s k=(P n).wall from rfl,back_impact_distance]
      have z := front l (by omega) a'
      rw [←a'] at z
      exact z

end
end SlabHeat3D
