import SlabHeat3D.M4RiseSharp

/-!
# M4: the input work at the first level (le:gr-identities, last line)

growing.tex, le:gr-identities, last line: `nε⟨Z_{0,l},𝖱_2F⟩=𝟏_{l=0}b_0χ⟨D_nF,F⟩` up to negligible
errors, "The first descent keeps both complete pairings, as in Lemma le:four-leg, after the
insertions and time shift are removed as above; this gives the first and last lines with
`‖D_n‖≤C`."

At the first level all `l` insertions follow the source (`recZ0_alloc`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FiniteMin
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0}

/-- **The allocation at the first level**: `Z_{0,l}(r)=∫_0^r((b_0(r-u))^l/l!)e^{(r-u)A}𝒫^l src(u)du`. -/
theorem recZ0_alloc (hs : Continuous src) (hc : Commute (A 0) (Pc 0)) (l : ℕ) (r : ℝ) :
    recZ A Pc Rs b0 src 0 l r=alloc (A 0) (Pc 0) b0 l src r := by
  induction l generalizing r with
  | zero =>
      simp only [recZ,levelZ,if_pos]
      exact (alloc_zero b0 hs r).symm
  | succ l ih =>
      have e : recZ A Pc Rs b0 src 0 (l+1) r=duh (A 0) (fun u => b0 • Pc 0 (recZ A Pc Rs b0 src 0 l u)) r := by
        simp only [recZ,levelZ,Nat.succ_ne_zero,if_false]
        congr 1; funext u; simp
      rw [e,alloc_succ b0 hc hs]
      congr 1; funext u; rw [ih]

end FiniteMin

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- `∫_0^N(κ_0+κ_1t)ϱ(t)dt≤13κ_0+κ_1(13/12)(1+N)^{12/13}`. -/
theorem int_aff_mark {N κ0 κ1 : ℝ} (hN : 0 ≤ N) :
    ∫ t in (0)..N,(κ0+κ1*t)*markDecay t=κ0*(∫ t in (0)..N,markDecay t)+κ1*∫ t in (0)..N,t*markDecay t := by
  have h1 : IntervalIntegrable markDecay MeasureTheory.volume 0 N := (mark_cont_on le_rfl hN).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => t*markDecay t) MeasureTheory.volume 0 N :=
    (continuousOn_id.mul (mark_cont_on le_rfl hN)).intervalIntegrable
  have h := intervalIntegral.integral_add (h1.const_mul κ0) (h2.const_mul κ1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  rw [← h]
  congr 1; funext t; ring

theorem int_aff_mark_le {N κ0 κ1 : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ κ0) (h1 : 0 ≤ κ1) :
    ∫ t in (0)..N,(κ0+κ1*t)*markDecay t ≤ 13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)) := by
  rw [int_aff_mark hN]
  have a := mark_int_tail (le_refl (0:ℝ)) hN
  have b := int_t_mark hN
  have e : EulerSum.delay193 0=1 := by unfold EulerSum.delay193; simp
  rw [e,mul_one] at a
  have := mul_le_mul_of_nonneg_left a h0
  have := mul_le_mul_of_nonneg_left b h1
  linarith

/-- **Readings meeting a new leg, after a weight `|w(t)|≤κ_0+κ_1t`.** -/
theorem pairB_new_aff (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (σ : Equiv.Perm (Fin (d+3)))
    (dd : J) {C N T' κ0 κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+T'),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)) (x : ℝ → Ten J (d+1)) (hx : Continuous x)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    PairB hν hε hs s2 hs2 (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))) T' 0
      ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)))) := by
  intro h p τm hlo hhi hτm
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  set R := readML s2 hs2 (rdCol hν hε hs h p τm)
  have hcont : Continuous fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))) :=
    hwt.smul (rise_term_cont hν hε hs σ dd x hx)
  set g : ℝ → ℝ := fun t => (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*((κ0+κ1*t)*markDecay t)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 N :=
    ((continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
      (mark_cont_on le_rfl hN))).intervalIntegrable)
  rw [← R.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 N)]
  refine (intervalIntegral.norm_integral_le_of_norm_le hN (MeasureTheory.ae_of_all _ fun t ht => ?_) hg).trans ?_
  · have ht' : t ∈ Set.Icc 0 N := ⟨ht.1.le,ht.2⟩
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have h2 := two_new_slab hν hε hs hn s2 hs2 σ dd hc ht'.1 h (le_refl (0:ℝ)) hlo
      (fun k u hu => decay u ⟨hu.1,hu.2.trans (by linarith [hhi k,ht'.2])⟩) p τm hτm hmeet (x t).ofLp
    rw [← norm_readML_sq] at h2
    have hsq : ‖R (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖^2 ≤
        (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay (t+0))*‖x t‖)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      exact h2
    have hm0 := (mark_decay_pos (show 0 ≤ t+0 by linarith [ht'.1])).le
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK hm0)) (norm_nonneg _)) (by norm_num)).mp hsq
    rw [add_zero] at h3
    have hm := (mark_decay_pos ht'.1).le
    calc abs (wt t)*‖R (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖
        ≤ (κ0+κ1*t)*(√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*X) := by
          refine mul_le_mul (hw t ht') (h3.trans ?_) (norm_nonneg _) (by nlinarith [ht'.1])
          exact mul_le_mul_of_nonneg_left (hX t ht') (by positivity)
      _ = g t := by simp only [g]; ring
  · simp only [g]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_aff_mark_le hN hκ0 hκ) (by positivity)

/-- At the first level (`d≤1`) every three read legs of a rise term contain a new leg. -/
theorem read_new_low {d : ℕ} (hd : d ≤ 1) (σ : Equiv.Perm (Fin (d+3))) :
    ∃ q : Fin 3,firstThree d q ∈ Set.range (riseSlots σ) := by
  by_contra hnew
  push Not at hnew
  obtain ⟨m0,hm0⟩ := old_slot σ (hnew 0)
  obtain ⟨m1,hm1⟩ := old_slot σ (hnew 1)
  obtain ⟨m2,hm2⟩ := old_slot σ (hnew 2)
  have hsub : ∀ a b : Fin d,a=b ∨ True := fun _ _ => Or.inr trivial
  rcases Nat.lt_or_ge d 1 with h | h
  · exact (Nat.lt_one_iff.mp h ▸ m0).elim0
  · have hd1 : d=1 := le_antisymm hd h
    subst hd1
    have e01 : m0=m1 := Subsingleton.elim _ _
    have := firstThree_inj 1 (hm0.symm.trans (e01 ▸ hm1))
    exact absurd this (by decide)

/-- **The return column of one rise term after `m` insertions, at the first level**:
read through a pair containing a new leg (`pairB_new_aff`). -/
theorem ret_new_sigma (hn : 0<n) {d : ℕ} (hd : d ≤ 1) (σ : Equiv.Perm (Fin (d+3))) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N κ0 κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t) (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    ‖retL U⁻¹ d (((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))))‖ ≤
      √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13))))) := by
  set W := ((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have ec : ∀ e : Fin 2 → Fin 3,(fun k : Fin 2 => (fun (_ : Fin 3) (i : I) => energyPositionRow U⁻¹ i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some) := fun e => by
    funext k i; exact (rdCol_zero_pos hν hε hs k i).symm
  have hsome : ∀ k : Fin 2,OptInj ((fun _ => (some : I → Option I)) k) := fun _ i i' y h1 h2 =>
    Option.some.inj (h1.trans h2.symm)
  obtain ⟨qn,hqn⟩ := read_new_low hd σ
  obtain ⟨b,c,h1,h2,h3⟩ := fin3_other qn
  have he : Injective ![qn,b] := vec2_inj h1
  have hk0 : ∀ k,![qn,b] k ≠ c := fun k => by fin_cases k <;> simp [h2,h3]
  have hpB := pairB_new_aff hν hε hs hn (firstThree d ∘ ![qn,b]) ((firstThree_inj d).comp he) σ dd hc hN hκ0 hκ decay
    ⟨0,by simpa using hqn⟩ x hx wt hwt hw hX
  have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
  have hr := hpow (fun _ => 0) (fun _ => false) (fun _ => some) (fun _ => le_rfl) (fun _ => le_rfl) hsome
  have hBp : 0 ≤ ((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
      ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13))))) := by positivity
  rw [norm_retL,return_read_sq,show (WithLp.toLp 2 W.ofLp : Ten J (d+3))=W from rfl]
  have h3' := read3_le_two (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow U⁻¹ i) c ![qn,b] he hk0
    hP (fun i => posRow_length hν hε hs i) dd W
  rw [ec ![qn,b]] at h3'
  calc _ ≤ √(physRowConst ν*(((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
      ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13))))))^2) :=
        Real.sqrt_le_sqrt (h3'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) hP))
    _ = _ := by rw [Real.sqrt_mul hP,Real.sqrt_sq hBp]

/-- **The descent of a rise followed by `m` insertions at the first level**: only readings
meeting a new leg occur; `‖∫_0^Nw\,𝖣^↓e^{t𝖢}𝒫^m𝖱x(t)dt‖≤c_d√P(j∑|a|)^m√{P^3}KX(13κ_0+κ_1\tfrac{13}{12}(1+N)^{12/13})`
for `|w(t)|≤κ_0+κ_1t`. -/
theorem new_desc_slab (hn : 0<n) {d : ℕ} (hd : d ≤ 1) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N κ0 κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    ‖∫ t in (0)..N,wt t • descL U⁻¹ d (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t))))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
      (√(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)))))) := by
  set P := grP U H a τ z (d+3)
  set Bσ := √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)))))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
  set E := fun (σ : Equiv.Perm (Fin (d+3))) (t : ℝ) => ex t
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  set V := fun t => ex t ((P^m) (riseL U⁻¹ d (x t)))
  have hPc := grP_comm (n:=n) (M:=M) hν hε hs H a τ z (d+3)
  have hPe : ∀ t : ℝ,Commute (P^m) (ex t) := fun t => (commute_exp_smul hPc t).pow_left m
  have hpe : ∀ (p : Equiv.Perm (Fin (d+3))) (t : ℝ),Commute (permL p) (ex t) := fun p t =>
    commute_exp_smul (permL_cSum _ p) t
  have hpP : ∀ p : Equiv.Perm (Fin (d+3)),Commute (permL p) (P^m) := fun p => (permL_grP U H a τ z p).pow_right m
  have hV : Continuous V := (exp_cont _).clm_apply ((P^m).continuous.comp ((riseL U⁻¹ d).continuous.comp hx))
  have hE : ∀ σ,Continuous (E σ) := fun σ => rise_term_cont hν hε hs σ dd x hx
  set c0 : ℝ := -(((d:ℝ)+1)/((d+3).factorial:ℝ))
  have hVs : ∀ t,V t=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (E σ t) := fun t => by
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hPe t).eq
    simp only [ContinuousLinearMap.mul_apply] at h1
    simp only [V,← h1,rise_sum U⁻¹ d dd (x t) (hsym t),map_smul,map_sum,E]
    rfl
  set Yint := ∫ t in (0)..N,wt t • V t
  have e1 : (fun t => wt t • descL U⁻¹ d (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t)))))=fun t => descL U⁻¹ d (wt t • V t) :=
    funext fun t => (map_smul _ _ _).symm
  rw [e1,(descL U⁻¹ d).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
  have hsY : ∀ p,permL p Yint=Yint := fun p => by
    rw [← (permL p).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [map_smul,V]
    congr 1
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T ((P^m) (riseL U⁻¹ d (x t)))) (hpe p t).eq
    have h2 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hpP p).eq
    simp only [ContinuousLinearMap.mul_apply] at h1 h2
    rw [h1,h2,permL_rise]
  have hYs : Yint=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (∫ t in (0)..N,wt t • E σ t) := by
    have hc : ∀ σ,Continuous fun t => (P^m) (wt t • E σ t) := fun σ => (P^m).continuous.comp (hwt.smul (hE σ))
    have e2 : (fun t => wt t • V t)=fun t => c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (wt t • E σ t) :=
      funext fun t => by rw [hVs,smul_comm,Finset.smul_sum]; simp only [map_smul]
    simp only [Yint,e2]
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_finset_sum fun σ _ => (hc σ).intervalIntegrable _ _]
    congr 1
    exact sum_congr rfl fun σ _ => (P^m).intervalIntegral_comp_comm (((hwt.smul (hE σ))).intervalIntegrable _ _)
  refine (desc_sym_le U⁻¹ d Yint hsY).trans ?_
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by exact_mod_cast (d+3).factorial_pos
  have hd1 : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  have hBσ : 0 ≤ Bσ := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    positivity
  have hret : ‖retL U⁻¹ d Yint‖ ≤ ((d:ℝ)+1)*Bσ := by
    rw [hYs,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hd1 hf.le)]
    calc ((d:ℝ)+1)/((d+3).factorial:ℝ)*‖∑ σ : Equiv.Perm (Fin (d+3)),retL U⁻¹ d ((P^m) (∫ t in (0)..N,wt t • E σ t))‖
        ≤ ((d:ℝ)+1)/((d+3).factorial:ℝ)*∑ σ : Equiv.Perm (Fin (d+3)),Bσ := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
          exact ret_new_sigma hν hε hs hn hd σ dd hH hτmax a τ hτ hτ' z m hc hN hκ0 hκ decay x hx wt hwt hw hX
      _ = ((d:ℝ)+1)*Bσ := by
          rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
          field_simp
  calc (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*‖retL U⁻¹ d Yint‖
      ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*(((d:ℝ)+1)*Bσ) := by gcongr
    _ = _ := by ring


/-- **The descent of a first-level allocation term**: in harmonic time
`nε𝖣^↓alloc_m(χS_0)(r)=b_0∫_0^{nr}w(t)𝖣^↓e^{t𝖢}𝒫^m𝖱G\,dt` with
`w=((ε²t)^m/m!)e^{-st/n}χ(r-t/n)`, `S_0=nε𝖱G`; for `|w|≤κ_0+κ_1t` it is at most
`|b_0|` times the bound of `new_desc_slab`. -/
theorem src_alloc_slab (hn : 0<n) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {b0 s C r κ0 κ1 Tst : ℝ} (hb0 : b0=n*ε^2) (hc : 0<C) (hr : 0 ≤ r)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1) (hTst : n*r+(0+(m:ℝ)*(H+τmax)) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp)
    (hw : ∀ t ∈ Set.Icc 0 (n*r),|(b0*(t/n))^m/(m.factorial:ℝ)*Real.exp (-(s*(t/n)))*χ (r-t/n)| ≤ κ0+κ1*t) :
    ‖((n:ℝ)*ε) • descL U⁻¹ 1 (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) (grP U H a τ z (1+3)) b0 m
        (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) G) r)‖ ≤
      abs b0*(((((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2)*
      (√(physRowConst ν)*((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*‖G‖)*(13*κ0+κ1*(13/12*(1+n*r)^((12:ℝ)/13))))))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set P := grP U H a τ z (1+3)
  set wt : ℝ → ℝ := fun t => (b0*(t/n))^m/(m.factorial:ℝ)*Real.exp (-(s*(t/n)))*χ (r-t/n)
  have hwt : Continuous wt :=
    ((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg))).mul
      (hχ.comp (continuous_const.sub (continuous_id.div_const _)))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=1+3) (D)ᵀ)
  have hV : Continuous fun t => descL U⁻¹ 1 (ex t ((P^m) (riseL U⁻¹ 1 G))) :=
    (descL U⁻¹ 1).continuous.comp ((exp_cont _).clm_apply continuous_const)
  have key : ((n:ℝ)*ε) • descL U⁻¹ 1 (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) P b0 m
      (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) G) r)=
      b0 • ∫ t in (0)..(n*r),wt t • descL U⁻¹ 1 (ex t ((P^m) (riseL U⁻¹ 1 ((fun _ : ℝ => G) t)))) := by
    rw [alloc_harm _ _ s b0 hn' m]
    have e1 : (fun t => ((b0*(t/n))^m/(m.factorial:ℝ)) • (Real.exp (-(s*(t/n))) •
        NormedSpace.exp (t • cSum (j:=1+3) (D)ᵀ) ((P^m) (χ (r-t/n) • (((n:ℝ)*ε) • riseL U⁻¹ 1) G))))=
        fun t => ((n:ℝ)*ε) • (wt t • ex t ((P^m) (riseL U⁻¹ 1 G))) := funext fun t => by
      simp only [map_smul,smul_smul,ContinuousLinearMap.smul_apply,wt,ex]; congr 1; ring
    rw [e1,intervalIntegral.integral_smul,map_smul,map_smul,smul_smul,smul_smul,
      ← (descL U⁻¹ 1).intervalIntegral_comp_comm]
    · simp only [map_smul]
      congr 1
      rw [hb0]; field_simp
    · exact (hwt.smul ((exp_cont _).clm_apply continuous_const)).intervalIntegrable _ _
  rw [key,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact new_desc_slab hν hε hs hn (d:=1) le_rfl dd hH hτmax a τ hτ hτ' z m hc (by positivity) hκ0 hκ
    (fun u hu => decay u ⟨hu.1,hu.2.trans hTst⟩) (fun _ => G) continuous_const (fun _ => hG) wt hwt hw
    (fun _ _ => le_rfl)

/-- The constant of the first descent: `48√P·√(P^3)K‖G‖`. -/
def srcK (ν C : ℝ) (G : Ten J 2) : ℝ :=
  (((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2*(√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*‖G‖))

/-- **le:gr-identities, last line (upper bound)**: the input work of the first level in the
factorial norm is `-2χ(r)⟨nε𝖣^↓Z_0(r),G⟩`, and with the first descent (`src_alloc_slab`, no
insertion: weight `|χ(r-t/n)|≤|χ(r)|+L_χt/n`; `l≥1` insertions: weight `≤e^{b_0r}C_χ(b_0/n)t`)
`⟨Ẑ_0,ŝrc⟩≤26‖G‖|b_0|Kχ(r)^2+2|χ(r)|‖G‖|b_0|K\tfrac{13}{12}(1+nr)^{12/13}(L_χ/n+∑_{m<P}(4∑|a|)^{m+1}e^{b_0r}C_χb_0/n)`. -/
theorem src_work (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
    {C r Lχ Cχ Tst : ℝ} (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc 0) (hc : 0<C) (hr : 0 ≤ r)
    (hTst : n*r+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ u ∈ Set.Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Set.Icc 0 r,|χ u| ≤ Cχ) :
    inner ℝ (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r)
        (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))) ≤
      2*‖G‖*(abs b0*srcK ν C G*13)*χ r^2+
      2*abs (χ r)*‖G‖*(abs b0*srcK ν C G*(13/12*(1+n*r)^((12:ℝ)/13))*
        (Lχ/n+∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  set Ka := srcK ν C G
  set Sa := ((1+3:ℕ):ℝ)*(∑ ν',|a ν'|)
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0 ⟨le_rfl,hr⟩)
  have hKa : 0 ≤ Ka := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    simp only [Ka,srcK]; positivity
  have hSa : 0 ≤ Sa := by positivity
  have hcomm : Commute ((n:ℝ) • cSum (j:=2*0+4) (D)ᵀ-sc 0 • 1) (grP U H a τ z (2*0+4)) := by
    have h1 := (grP_comm (n:=n) (M:=M) hν hε hs H a τ z (2*0+4)).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun T => T v) h1.eq
    simp only [ContinuousLinearMap.mul_apply] at this ⊢
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      map_sub,map_smul,this]
  have hsrcc : Continuous fun u => χ u • S0 := hχ.smul continuous_const
  have hal : ∀ l,Z 0 l r=alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-sc 0 • 1) (grP U H a τ z (1+3)) b0 l
      (fun u => χ u • S0) r := fun l => by
    simp only [Z]; unfold recSlab
    exact recZ0_alloc _ _ _ b0 hsrcc hcomm l r
  set y := slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r
  have hy : y=∑ l ∈ range (P+1),Z 0 l r := rfl
  -- the work identity
  have hw0 : facW 0^2=((1+3).factorial:ℝ) := facW_sq 0
  have e1 : inner ℝ (facW 0 • y) (facW 0 • (χ r • S0))=
      -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 y) G := by
    have hr := rise_work_fact U⁻¹ 1 G y ((n:ℝ)*ε)
    simp only [S0,real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.smul_apply] at hr ⊢
    have : ((1+3).factorial:ℝ)=24 := by norm_num [Nat.factorial]
    have h2 : ((1+1).factorial:ℝ)=2 := by norm_num [Nat.factorial]
    rw [this,h2] at hr
    rw [this] at hw0
    have hr' : 24*(((n:ℝ)*ε)*inner ℝ y ((riseL U⁻¹ 1) G))=-(((n:ℝ)*ε)*2)*inner ℝ ((descL U⁻¹ 1) y) G := by
      rw [← hr]
    calc _ = χ r*(facW 0^2*(((n:ℝ)*ε)*inner ℝ y ((riseL U⁻¹ 1) G))) := by ring
      _ = χ r*(24*(((n:ℝ)*ε)*inner ℝ y ((riseL U⁻¹ 1) G))) := by rw [hw0]
      _ = _ := by rw [hr']; ring
  rw [e1]
  -- the descent bound
  have hD : ‖((n:ℝ)*ε) • descL U⁻¹ 1 y‖ ≤ abs b0*Ka*(13*abs (χ r)+Lχ/n*(13/12*(1+n*r)^((12:ℝ)/13)))+
      ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13))) := by
    rw [hy,map_sum,smul_sum,sum_range_succ']
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)) ?_)
      (le_of_eq (add_comm _ _)))
    rotate_left
    · rw [hal 0]
      have h0 := src_alloc_slab hν hε hs hn dd hH hτmax a τ hτ hτ' z 0 (s:=sc 0) hb0 hc hr (abs_nonneg (χ r))
        (div_nonneg hL hn'.le) (by have : (0:ℝ) ≤ (P:ℝ)*(H+τmax) := by positivity
                                   simp only [Nat.cast_zero,zero_mul,add_zero]; linarith) decay χ hχ G hG
        (fun t ht => by
          have hu : r-t/n ∈ Set.Icc 0 r := by
            constructor
            · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
              linarith
            · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
              linarith
          have he : Real.exp (-(sc 0*(t/n))) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : 0 ≤ sc 0*(t/n) := mul_nonneg hsc (div_nonneg ht.1 hn'.le)
            linarith)
          have hl := hLip _ hu
          rw [show r-(r-t/n)=t/n by ring] at hl
          have h3 : |χ (r-t/n)| ≤ |χ r|+Lχ/n*t := by
            have := abs_sub_abs_le_abs_sub (χ (r-t/n)) (χ r)
            rw [div_mul_eq_mul_div,mul_div_assoc]; linarith
          simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
          rw [abs_mul,abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(sc 0*(t/n)))*|χ (r-t/n)| ≤ 1*|χ (r-t/n)| :=
                mul_le_mul_of_nonneg_right he (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact h3)
      refine h0.trans (le_of_eq ?_)
      simp only [Ka,srcK,pow_zero,one_mul]; ring
    · have hml : m+1 ≤ P := mem_range.mp hm
      rw [hal (m+1)]
      have hκ1 : 0 ≤ Real.exp (b0*r)*Cχ*(b0/n) := by positivity
      have h1 := src_alloc_slab hν hε hs hn dd hH hτmax a τ hτ hτ' z (m+1) (s:=sc 0) hb0 hc hr le_rfl hκ1
        (by have : ((m+1:ℕ):ℝ)*(H+τmax) ≤ (P:ℝ)*(H+τmax) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (by linarith [hτ'])
            linarith) decay χ hχ G hG
        (fun t ht => by
          have hu : r-t/n ∈ Set.Icc 0 r := by
            constructor
            · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
              linarith
            · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
              linarith
          have hy0 : 0 ≤ b0*(t/n) := mul_nonneg hb (div_nonneg ht.1 hn'.le)
          have hyr : b0*(t/n) ≤ b0*r := by
            refine mul_le_mul_of_nonneg_left ?_ hb
            rw [div_le_iff₀ hn']; nlinarith [ht.2]
          have he : Real.exp (-(sc 0*(t/n))) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : 0 ≤ sc 0*(t/n) := mul_nonneg hsc (div_nonneg ht.1 hn'.le)
            linarith)
          have hc1 : (b0*(t/n))^(m+1)/((m+1).factorial:ℝ) ≤ b0*(t/n)*Real.exp (b0*r) :=
            (pow_fact_le hy0 (by omega)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hyr) hy0)
          have hc0 : 0 ≤ (b0*(t/n))^(m+1)/((m+1).factorial:ℝ) := by positivity
          rw [abs_mul,abs_mul,abs_of_nonneg hc0,abs_of_pos (Real.exp_pos _),zero_add]
          have hχu := hCχ _ hu
          calc (b0*(t/n))^(m+1)/((m+1).factorial:ℝ)*Real.exp (-(sc 0*(t/n)))*|χ (r-t/n)|
              ≤ (b0*(t/n)*Real.exp (b0*r))*1*Cχ := by
                gcongr
            _ = Real.exp (b0*r)*Cχ*(b0/n)*t := by ring)
      refine h1.trans (le_of_eq ?_)
      simp only [Ka,srcK,Sa]; ring
  have hGn := norm_nonneg G
  have hin := abs_real_inner_le_norm (((n:ℝ)*ε) • descL U⁻¹ 1 y) G
  have hab := neg_abs_le (inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 y) G)
  have hχa := abs_nonneg (χ r)
  have key : -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 y) G ≤ 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 y‖) := by
    have : -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 y) G ≤ abs (-(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 y) G) := le_abs_self _
    rw [abs_mul,abs_neg,abs_mul,abs_two] at this
    calc _ ≤ _ := this
      _ ≤ 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 y‖) := by
        rw [mul_comm ‖G‖]
        exact mul_le_mul_of_nonneg_left hin (by positivity)
  refine key.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hχa) hGn)
  have hsq : abs (χ r)*abs (χ r)=χ r^2 := by rw [← abs_mul,abs_mul_self,sq]
  have e3 : 2*abs (χ r)*‖G‖*(abs b0*Ka*(13*abs (χ r)+Lχ/n*(13/12*(1+n*r)^((12:ℝ)/13)))+
      ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13))))=
      2*‖G‖*(abs b0*Ka*13)*(abs (χ r)*abs (χ r))+
      2*abs (χ r)*‖G‖*(abs b0*Ka*(13/12*(1+n*r)^((12:ℝ)/13))*
        (Lχ/n+∑ m ∈ range P,Sa^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n)))) := by
    have hsum : ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13)))=
        abs b0*Ka*(13/12*(1+n*r)^((12:ℝ)/13))*∑ m ∈ range P,Sa^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n)) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  rw [hsq] at e3
  calc 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 y‖)=2*abs (χ r)*‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 y‖ := by ring
    _ ≤ _ := h2
    _ = _ := e3

end

end SlabHeat3D
