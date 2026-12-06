import SlabHeat3D.ImpactClock
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Choose the half-width in a/n. In units of normal distance it must
fit before the first hit, between successive hits and after the last. -/
structure ImpactWindows (D X T : ℝ) (s : Bool) (k : ℝ) (J : ℕ) (ρ : ℝ) : Prop where
  speed : 0<normalTravel D k
  width : 0<ρ
  first : normalTravel D k*ρ<firstSpan (firstWall s k) X
  apart : 2*(normalTravel D k*ρ)<1
  last : normalTravel D k*ρ<1-rayGap D X T s k J

variable {D X T k ρ : ℝ} {s : Bool} {J : ℕ}

theorem small_impact_windows (hd : 0<D) (hk : Real.sin k≠0) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (h : rayGap D X T s k J ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),ImpactWindows D X T s k J ρ := by
  have l : 0<firstSpan (firstWall s k) X := by
    unfold firstSpan
    split <;> linarith [hx.1,hx.2]
  have c : Tendsto (fun r => normalTravel D k*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul (normalTravel D k)
  filter_upwards [self_mem_nhdsWithin,c.eventually (gt_mem_nhds l),
    c.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    c.eventually (gt_mem_nhds (sub_pos.mpr h.2))] with r hr a b z
  exact ⟨normal_travel_pos hd hk,hr,a,by linarith,z⟩

theorem outside_away {t : ℝ} {τ : ℕ → ℝ} {w : Bool} (hn : 0<n)
    (ht : t ∈ outsideImpacts n T ρ τ J) (v : Bool) :
    t ∈ awayFromFace n T ρ τ w J v := by
  refine ⟨ht.1,fun i hi _ => le_of_not_gt fun h => ht.2 ?_⟩
  have np : (0:ℝ)<n := by positivity
  have a := abs_lt.mp h
  exact Set.mem_iUnion₂.mpr ⟨i,hi,(le_div_iff₀ np).mp (by linarith),
    (div_le_iff₀ np).mp (by linarith)⟩

variable (h : ImpactWindows D X T s k J ρ)
local notation "τ" => impactTime D X s k
include h

theorem ImpactWindows.ordered {i j : ℕ} (ij : i<j) : τ i+ρ<τ j-ρ := by
  have a : (i:ℝ)+1≤j := by exact_mod_cast ij
  have v := h.speed
  apply (mul_lt_mul_iff_right₀ v).mp
  rw [mul_add,mul_sub,impactTime,impactTime,mul_div_cancel₀ _ v.ne',mul_div_cancel₀ _ v.ne']
  linarith [h.apart]

theorem ImpactWindows.ends {i : ℕ} (hi : i<J) :
    0<τ i-ρ ∧ τ i+ρ<T ∧
    rayGap D X (τ i-ρ) s k i ∈ Set.Ioo (0:ℝ) 1 ∧
    rayGap D X (τ i+ρ) s k (i+1) ∈ Set.Ioo (0:ℝ) 1 := by
  have a : (i:ℝ)+1≤J := by exact_mod_cast hi
  have v := h.speed
  have b := h.last
  unfold rayGap at b
  have e : normalTravel D k*τ i=firstSpan (firstWall s k) X+i :=
    mul_div_cancel₀ _ v.ne'
  have z := mul_pos v h.width
  refine ⟨(mul_lt_mul_iff_right₀ v).mp ?_,(mul_lt_mul_iff_right₀ v).mp ?_,?_,?_⟩
  all_goals simp only [rayGap,Set.mem_Ioo,Nat.cast_succ,mul_add,mul_sub,mul_zero,e]
  all_goals (try constructor) <;> linarith [h.first,h.apart,Nat.cast_nonneg (α:=ℝ) i]

theorem ImpactWindows.opposite_away (hn : 0<n) {i : ℕ} (hi : i<J) {t : ℝ}
    (ht : t ∈ impactInterval n (τ i) ρ) :
    t ∈ awayFromFace n T ρ τ (firstWall s k) J (!(imageWall (firstWall s k) i)) := by
  have np : (0:ℝ)<n := by positivity
  have a := (le_div_iff₀ np).mpr ht.1
  have b := (div_le_iff₀ np).mpr ht.2
  refine ⟨⟨(mul_nonneg (h.ends hi).1.le np.le).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_right (h.ends hi).2.1.le np.le)⟩,?_⟩
  intro j _ hj
  rcases lt_trichotomy i j with e|e|e
  · exact le_trans (by linarith [h.ordered e]) (neg_le_abs _)
  · subst j
    simp at hj
  · exact le_trans (by linarith [h.ordered e]) (le_abs_self _)

end
end SlabHeat3D
