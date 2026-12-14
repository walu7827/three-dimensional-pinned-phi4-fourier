import SlabHeat3D.Bonded.CutInterpolation

/-! # M3, Lemma st-symbol: the inserted bond cumulant

Paper (proof of Lemma st-symbol): "Each step inserts the cumulant of a
local squared bond ... Summing over the insertion and the cut bonds, with
part of the diameter paying the distance of the two points and part the
distance of the first point to the nearest cut bond".

For four sites `s₀,s₁,s₂,s₃` with `s₂,s₃` neighbours (or equal) the
connected four-point function
`V=μ[q_{s₀}q_{s₁}q_{s₂}q_{s₃}]-μ[q_{s₀}q_{s₁}]μ[q_{s₂}q_{s₃}]` is bounded
by three two-group splittings of `le:cumulant` (`static_two_group_estimate`)
and the vanishing of odd position moments. Together they pay
`exp(-a(d(s₀,s₁)+δ)/3)`, `δ` the distance of `s₀` to `{s₂,s₃}`.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
local notation "J₀" => Set.Icc (0:ℝ) 1

theorem hamiltonian_neg (ν g ε : ℝ) (q p : Field n M) :
    hamiltonian ν g ε (-q) (-p)=hamiltonian ν g ε q p := by
  unfold hamiltonian potential
  simp only [Pi.neg_apply]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by ring
  · congr 1
    · exact Finset.sum_congr rfl fun s _ => by ring
    · congr 1; congr 1
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
      · exact Finset.sum_congr rfl fun s _ => by ring

theorem tilt_neg (ε : ℝ) (c q : Field n M) : tiltEnergy ε c (-q)=tiltEnergy ε c q := by
  unfold tiltEnergy; simp only [Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem phase_neg_preserving : MeasurePreserving (fun x : Ph => -x) volume volume := by
  have a : MeasurePreserving (Neg.neg : Field n M → Field n M) volume volume :=
    Measure.measurePreserving_neg _
  exact a.prod a

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "Λ" => staticLaw ν g ε c h

include hν hg he hc hh in
/-- The Gibbs law is invariant under `(q,p) ↦ (-q,-p)`. -/
theorem static_neg (f : Ph → ℝ) : (∫ x,f (-x) ∂Λ)=∫ x,f x ∂Λ := by
  rw [static_expectation hν hg he c hc hh,static_expectation hν hg he c hc hh]
  congr 1
  have e := (MeasurableEquiv.neg Ph).measurable_toFun
  have k : MeasurePreserving (MeasurableEquiv.neg Ph) volume volume := phase_neg_preserving
  rw [← k.integral_comp' (fun x => staticWeight ν g ε c h x*f x)]
  congr 1; funext x
  change staticWeight ν g ε c h x*f (-x)=staticWeight ν g ε c h (-x)*f (-x)
  congr 1
  unfold staticWeight
  change _=Real.exp (-hamiltonian ν g ε (-x.1) (-x.2)+(h-1)*tiltEnergy ε c (-x.1))
  rw [hamiltonian_neg,tilt_neg]

include hν hg he hc hh in
theorem position_mean_zero (i : I) : (∫ x,x.1 i ∂Λ)=0 := by
  have e := static_neg hν hg he c hc hh (fun x => x.1 i)
  change (∫ x,-x.1 i ∂Λ)=_ at e
  rw [integral_neg] at e
  linarith

/-! ### Four position labels -/

/-- Position labels at four sites, the first raised to the power `p`
(`p=1`: the covariance `Σ`; `p=3`: the matrix `N₃`). -/
def posLabels (p : ℕ) (s : Fin 4 → I) : Fin 4 → Ph → ℝ :=
  fun k x => x.1 (s k)^(if k=0 then p else 1)

/-- Moments of the four position labels. -/
def fourMom (ν g ε : ℝ) (c : Field n M) (h : ℝ) (p : ℕ) (s : Fin 4 → I) (b : Finset (Fin 4)) : ℝ :=
  labelMoment (staticLaw ν g ε c h) (posLabels p s) b

omit [NeZero M] [BondWeights n] in
theorem site_power_test [NeZero M] (i : I) (k : ℕ) (hk : k≤4) : SiteTest i 4 (fun x => x.1 i^k) := by
  simpa using site_monomial_test i k 0 (by omega) 1

/-- The constant of one two-group splitting with at most four labels. -/
def splitConst (ν g : ℝ) : ℝ :=
  (slabGreenBound ν g+1)*(4:ℝ)^2*max 1 (siteMomentCost ν 4 4)^4

theorem splitConst_nonneg (hν : 0<ν) (hg : 0≤g) : 0≤splitConst ν g := by
  have := slab_green_bound_pos hν hg
  unfold splitConst; positivity

local notation "a" => slabDecayRate ν g
local notation "d" => slabDistance
local notation "P" => splitConst ν g
variable (p : ℕ) (hp : Odd p) (hp4 : p≤4)
local notation "mom" => fourMom ν g ε c h p

include hν hg he hc hh hp4 in
theorem four_split (s : Fin 4 → I) (u v : Finset (Fin 4)) (huv : Disjoint u v) (L : ℝ)
    (sep : ∀ i ∈ u,∀ j ∈ v,L≤d (s i) (s j)) :
    |mom s (u ∪ v)-mom s u*mom s v|≤P*Real.exp (-a*L) := by
  have b := static_two_group_estimate hν hg he c hc hh (by norm_num : (0:ℝ)≤4) s
    (posLabels p s) (fun k => site_power_test (s k) _ (by split_ifs <;> omega)) (r:=4)
    (static_gradient_covariance hν hg he c hc hh) slabDistance slab_distance_self
    (slab_decay_pos hν hg).le (slab_green_bound_pos hν hg).le
    (slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=0) (fun _ => le_rfl))
    u v ((card_le_univ u).trans_eq (Fintype.card_fin 4)) ((card_le_univ v).trans_eq (Fintype.card_fin 4)) huv L sep
  refine (le_of_eq_of_le (by rfl) b).trans ?_
  have hB : 0≤siteMomentCost ν 4 4 := site_cost_nonneg ν (by norm_num) 4
  have k : u.card+v.card≤4 := by rw [← card_union_of_disjoint huv]; exact (card_le_univ _).trans_eq (Fintype.card_fin 4)
  have m : siteMomentCost ν 4 4^(u.card+v.card)≤max 1 (siteMomentCost ν 4 4)^4 :=
    (pow_le_pow_left₀ hB (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) k)
  have := slab_green_bound_pos hν hg
  unfold splitConst
  have e : 0≤(slabGreenBound ν g+1)*((4:ℕ):ℝ)^2*Real.exp (-a*L) := by positivity
  calc (slabGreenBound ν g+1)*((4:ℕ):ℝ)^2*Real.exp (-a*L)*siteMomentCost ν 4 4^(u.card+v.card)
      ≤ (slabGreenBound ν g+1)*((4:ℕ):ℝ)^2*Real.exp (-a*L)*max 1 (siteMomentCost ν 4 4)^4 :=
        mul_le_mul_of_nonneg_left m e
    _ = _ := by push_cast; ring

include hν hg he hc hh hp in
theorem mom_single (s : Fin 4 → I) (k : Fin 4) : mom s {k}=0 := by
  simp only [fourMom,labelMoment,Finset.prod_singleton,posLabels]
  have ho : Odd (if k=0 then p else 1) := by split_ifs; exacts [hp,odd_one]
  have e := static_neg hν hg he c hc hh (fun x => x.1 (s k)^(if k=0 then p else 1))
  change (∫ x,(-x.1 (s k))^(if k=0 then p else 1) ∂Λ)=_ at e
  simp only [ho.neg_pow,integral_neg] at e
  linarith

include hν hg he hc hh hp hp4 in
theorem mom_pair_le (s : Fin 4 → I) (k l : Fin 4) (ne : k≠l) : |mom s {k,l}|≤P*Real.exp (-a*d (s k) (s l)) := by
  have := four_split hν hg he c hc hh p hp4 s {k} {l} (by simpa using ne) (d (s k) (s l))
    (by intro i hi j hj; simp only [Finset.mem_singleton] at hi hj; subst hi hj; exact le_rfl)
  rwa [mom_single hν hg he c hc hh p hp s,zero_mul,sub_zero,show ({k} ∪ {l} : Finset (Fin 4))={k,l} by rfl]
    at this

include hν hg he hc hh hp hp4 in
theorem mom_pair_bound (s : Fin 4 → I) (k l : Fin 4) (ne : k≠l) : |mom s {k,l}|≤P := by
  refine (mom_pair_le hν hg he c hc hh p hp hp4 s k l ne).trans ?_
  have := splitConst_nonneg hν hg
  have := slab_decay_pos hν hg
  have := slab_distance_nonneg (s k) (s l)
  have : Real.exp (-a*d (s k) (s l))≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

/-- The connected four-point function. -/
def fourConnected (ν g ε : ℝ) (c : Field n M) (h : ℝ) (p : ℕ) (s : Fin 4 → I) : ℝ :=
  fourMom ν g ε c h p s univ-fourMom ν g ε c h p s {0,1}*fourMom ν g ε c h p s {2,3}

/-- Elementary: with the triangle relations of the three distances, the
best of the three splittings pays a third of `d+δ₀`. -/
theorem split_max_ge {e δ₀ δ₁ : ℝ} (h0 : 0≤δ₀) (h1 : 0≤δ₁) (a1 : δ₀≤e+δ₁) (a2 : δ₁≤e+δ₀)
    (a3 : e≤δ₀+δ₁+1) :
    e+δ₀≤3*max (min δ₀ δ₁) (max (min e δ₀) (min e δ₁))+1 := by
  rcases le_total e δ₀ with p|p <;> rcases le_total e δ₁ with q|q <;> rcases le_total δ₀ δ₁ with r|r <;>
    simp only [min_eq_left,min_eq_right,p,q,r] <;>
    first
    | (have := le_max_left (min δ₀ δ₁) (max (min e δ₀) (min e δ₁)); simp only [min_eq_left,min_eq_right,p,q,r] at this; linarith)
    | (have := le_max_right (min δ₀ δ₁) (max (min e δ₀) (min e δ₁)); have b := le_max_left (min e δ₀) (min e δ₁); simp only [min_eq_left,min_eq_right,p,q,r] at this b; linarith)
    | (have := le_max_right (min δ₀ δ₁) (max (min e δ₀) (min e δ₁)); have b := le_max_right (min e δ₀) (min e δ₁); simp only [min_eq_left,min_eq_right,p,q,r] at this b; linarith)
    | (have u := le_max_right (min δ₀ δ₁) (max (min e δ₀) (min e δ₁)); have b := le_max_left (min e δ₀) (min e δ₁); have b' := le_max_right (min e δ₀) (min e δ₁); simp only [min_eq_left,min_eq_right,p,q,r] at u b b'; linarith)

theorem slab_distance_comm (i j : I) : d i j=d j i := by
  unfold slabDistance; rw [slab_steps_symm]

include hν hg he hc hh hp hp4 in
/-- **The connected four-point function decays in `d(s₀,s₁)+d(s₀,{s₂,s₃})`.** -/
theorem four_connected_bound (s : Fin 4 → I) (hs : d (s 2) (s 3)≤1) :
    |fourConnected ν g ε c h p s|≤P*(1+P)*Real.exp (a/3)*
      Real.exp (-a*(d (s 0) (s 1)+min (d (s 0) (s 2)) (d (s 0) (s 3)))/3) := by
  set e := d (s 0) (s 1)
  set δ₀ := min (d (s 0) (s 2)) (d (s 0) (s 3))
  set δ₁ := min (d (s 1) (s 2)) (d (s 1) (s 3))
  have P0 := splitConst_nonneg hν hg
  have a0 := (slab_decay_pos hν hg).le
  have tri := slab_distance_triangle (n:=n) (M:=M)
  have cm := slab_distance_comm (n:=n) (M:=M)
  have nn := slab_distance_nonneg (n:=n) (M:=M)
  have V := fourConnected ν g ε c h p s
  have mu : (univ : Finset (Fin 4))={0,1} ∪ {2,3} := by decide
  have m0 : (univ : Finset (Fin 4))={0} ∪ {1,2,3} := by decide
  have m1 : (univ : Finset (Fin 4))={1} ∪ {0,2,3} := by decide
  -- three splittings
  have hA : |fourConnected ν g ε c h p s|≤P*Real.exp (-a*min δ₀ δ₁) := by
    have := four_split hν hg he c hc hh p hp4 s {0,1} {2,3} (by decide) (min δ₀ δ₁) (by
      intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))
    rwa [← mu] at this
  have p23 := mom_pair_bound hν hg he c hc hh p hp hp4 s 2 3 (by decide)
  have p01 := mom_pair_le hν hg he c hc hh p hp hp4 s 0 1 (by decide)
  have pr : |mom s {0,1}*mom s {2,3}|≤P*P*Real.exp (-a*e) := by
    rw [abs_mul]
    calc |mom s {0,1}| *|mom s {2,3}|≤P*Real.exp (-a*e)*P :=
          mul_le_mul p01 p23 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hB0 : |fourConnected ν g ε c h p s|≤P*Real.exp (-a*min e δ₀)+P*P*Real.exp (-a*e) := by
    have := four_split hν hg he c hc hh p hp4 s {0} {1,2,3} (by decide) (min e δ₀) (by
      intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      subst hi
      rcases hj with rfl|rfl|rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))
    rw [← m0,mom_single hν hg he c hc hh p hp s,zero_mul,sub_zero] at this
    unfold fourConnected
    exact (abs_sub _ _).trans (add_le_add this pr)
  have hB1 : |fourConnected ν g ε c h p s|≤P*Real.exp (-a*min e δ₁)+P*P*Real.exp (-a*e) := by
    have := four_split hν hg he c hc hh p hp4 s {1} {0,2,3} (by decide) (min e δ₁) (by
      intro i hi j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      subst hi
      rcases hj with rfl|rfl|rfl
      · rw [cm]; exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))
    rw [← m1,mom_single hν hg he c hc hh p hp s,zero_mul,sub_zero] at this
    unfold fourConnected
    exact (abs_sub _ _).trans (add_le_add this pr)
  -- the best splitting
  have ex (x y : ℝ) (hx : x≤y) : Real.exp (-a*y)≤Real.exp (-a*x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have best : |fourConnected ν g ε c h p s|≤P*(1+P)*Real.exp (-a*max (min δ₀ δ₁) (max (min e δ₀) (min e δ₁))) := by
    have k (x : ℝ) (hx : x≤e) (hb : |fourConnected ν g ε c h p s|≤P*Real.exp (-a*x)+P*P*Real.exp (-a*e)) :
        |fourConnected ν g ε c h p s|≤P*(1+P)*Real.exp (-a*x) := by
      have := ex x e hx
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg P0 P0)]
    rcases max_choice (min δ₀ δ₁) (max (min e δ₀) (min e δ₁)) with q|q <;> rw [q]
    · nlinarith [Real.exp_pos (-a*min δ₀ δ₁),mul_nonneg P0 P0]
    · rcases max_choice (min e δ₀) (min e δ₁) with r|r <;> rw [r]
      · exact k _ (min_le_left _ _) hB0
      · exact k _ (min_le_left _ _) hB1
  -- triangle relations
  have t1 : δ₀≤e+δ₁ := by
    rcases min_choice (d (s 1) (s 2)) (d (s 1) (s 3)) with u|u
    · have := tri (s 0) (s 1) (s 2); have := min_le_left (d (s 0) (s 2)) (d (s 0) (s 3)); linarith
    · have := tri (s 0) (s 1) (s 3); have := min_le_right (d (s 0) (s 2)) (d (s 0) (s 3)); linarith
  have t2 : δ₁≤e+δ₀ := by
    rcases min_choice (d (s 0) (s 2)) (d (s 0) (s 3)) with u|u
    · have := tri (s 1) (s 0) (s 2); have := min_le_left (d (s 1) (s 2)) (d (s 1) (s 3)); rw [cm (s 1) (s 0)] at *; linarith
    · have := tri (s 1) (s 0) (s 3); have := min_le_right (d (s 1) (s 2)) (d (s 1) (s 3)); rw [cm (s 1) (s 0)] at *; linarith
  have t3 : e≤δ₀+δ₁+1 := by
    have h23 := hs
    have h32 : d (s 3) (s 2)≤1 := by rw [cm]; exact hs
    rcases min_choice (d (s 0) (s 2)) (d (s 0) (s 3)) with u|u <;>
      rcases min_choice (d (s 1) (s 2)) (d (s 1) (s 3)) with v|v
    · have := tri (s 0) (s 2) (s 1); rw [cm (s 2) (s 1)] at this; linarith
    · have := tri (s 0) (s 2) (s 1); have := tri (s 2) (s 3) (s 1); rw [cm (s 2) (s 1),cm (s 3) (s 1)] at *; linarith
    · have := tri (s 0) (s 3) (s 1); have := tri (s 3) (s 2) (s 1); rw [cm (s 3) (s 1),cm (s 2) (s 1)] at *; linarith
    · have := tri (s 0) (s 3) (s 1); rw [cm (s 3) (s 1)] at this; linarith
  have key := split_max_ge (le_min (nn _ _) (nn _ _)) (le_min (nn _ _) (nn _ _)) t1 t2 t3
  refine best.trans ?_
  rw [mul_assoc (P*(1+P)),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

end
end SlabHeat3D.Bonded
