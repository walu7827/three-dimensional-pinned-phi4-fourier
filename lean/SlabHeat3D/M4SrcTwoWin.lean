import SlabHeat3D.M4SrcWorkS

/-!
# M4: the first descent with the decay on a fixed multiple of the crossing time

technical.tex, ⑥ (the normalization paragraph): "the reflected propagator is estimated on a fixed
multiple of the crossing time. An integrable maximum entry paired with two square sums gives a
tail of order `T^{-1/6}` after cutting a return at microscopic time `T`."

The decay `positionMaximum(u)≤C_A(1+u)^{-7/6}` holds for `u≤An` with a constant that grows with
`A` (`slab_position_decay_q`: `e^{c(1+A)}`). The source work of the test runs over the times
`t≤nB_*` with `B_*=k`. Cut the time integral of a pair reading at `N_1=A_0n`: before the cut use the
constant `C_1` of the fixed window, after it the constant `C` of the long window, which only
multiplies the tail `13(κ_0+κ_1N)(1+N_1)^{-1/13}` (`pairB_two_win`). The constant in front of
`∫χ^2` is then the fixed-window one, as in the paper's `E(r)\le qE(r-T_0)+C∫χ^2+η`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The constant of a pair reading with the decay cut at `N_1`. -/
def twoWinK (ν C1 C N1 N κ0 κ1 : ℝ) : ℝ :=
  EulerSum.mixedCost44 ν C1*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)))+
    EulerSum.mixedCost44 ν C*(13*(κ0+κ1*N)*EulerSum.delay193 N1)

theorem twoWinK_nonneg (ν : ℝ) {C1 C N1 N κ0 κ1 : ℝ} (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1) (hN : 0 ≤ N)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1) : 0 ≤ twoWinK ν C1 C N1 N κ0 κ1 := by
  unfold twoWinK
  have := (EulerSum.mixed_cost_pos (ν:=ν) hc1).le
  have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have := (EulerSum.delay193_pos hN1).le
  positivity

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem pairB_add {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) {W1 W2 : Ten J j} {T h0 B1 B2 : ℝ}
    (h1 : PairB hν hε hs s2 hs2 W1 T h0 B1) (h2 : PairB hν hε hs s2 hs2 W2 T h0 B2) :
    PairB hν hε hs s2 hs2 (W1+W2) T h0 (B1+B2) := by
  intro h p τm hlo hhi hτm
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h1 h p τm hlo hhi hτm) (h2 h p τm hlo hhi hτm))

include hν hε hs in
/-- **The tail of a pair reading after the cut** `N_1`: on `[N_1,N]` the weight is at most
`κ_0+κ_1N` and the entry decays with the long-window constant `C`. -/
theorem pairB_tail (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (σ : Equiv.Perm (Fin (d+3)))
    (dd : J) {C N1 N T' κ0 κ1 X : ℝ} (hc : 0<C) (hN1 : 0 ≤ N1) (hN : N1 ≤ N) (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+T'),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)) (x : ℝ → Ten J (d+1)) (hx : Continuous x)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    PairB hν hε hs s2 hs2 (∫ t in N1..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))) T' 0
      ((√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*(κ0+κ1*N)*EulerSum.delay193 N1)) := by
  intro h p τm hlo hhi hτm
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN1.trans hN⟩)
  set R := readML s2 hs2 (rdCol hν hε hs h p τm)
  have hcont : Continuous fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))) :=
    hwt.smul (rise_term_cont hν hε hs σ dd x hx)
  set g : ℝ → ℝ := fun t => (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*((κ0+κ1*N)*markDecay t)
  have hg : IntervalIntegrable g MeasureTheory.volume N1 N :=
    ((continuousOn_const.mul (continuousOn_const.mul (mark_cont_on hN1 hN))).intervalIntegrable)
  rw [← R.intervalIntegral_comp_comm (hcont.intervalIntegrable N1 N)]
  refine (intervalIntegral.norm_integral_le_of_norm_le hN (MeasureTheory.ae_of_all _ fun t ht => ?_) hg).trans ?_
  · have ht' : t ∈ Set.Icc 0 N := ⟨hN1.trans ht.1.le,ht.2⟩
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
    have hwN : |wt t| ≤ κ0+κ1*N := (hw t ht').trans (by nlinarith [ht'.2])
    calc abs (wt t)*‖R (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖
        ≤ (κ0+κ1*N)*(√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*X) := by
          refine mul_le_mul hwN (h3.trans ?_) (norm_nonneg _) (by nlinarith [hN1.trans hN])
          exact mul_le_mul_of_nonneg_left (hX t ht') (by positivity)
      _ = g t := by simp only [g]; ring
  · simp only [g]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have hκN : 0 ≤ κ0+κ1*N := by nlinarith [hN1.trans hN]
    have := mul_le_mul_of_nonneg_left (mark_int_tail hN1 hN) hκN
    have hc0 : 0 ≤ √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X := by positivity
    calc (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*((κ0+κ1*N)*∫ t in N1..N,markDecay t)
        ≤ (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*((κ0+κ1*N)*(13*EulerSum.delay193 N1)) :=
          mul_le_mul_of_nonneg_left this hc0
      _ = _ := by ring

include hν hε hs in
/-- **A pair reading with the decay cut at `N_1`**: the fixed-window constant `C_1` up to the cut,
the long-window constant `C` only on the tail. -/
theorem pairB_two_win (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (σ : Equiv.Perm (Fin (d+3)))
    (dd : J) {C1 C N1 N T' κ0 κ1 X : ℝ} (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1) (hN : 0 ≤ N)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) (N1+T'),positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+T'),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)) (x : ℝ → Ten J (d+1)) (hx : Continuous x)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    PairB hν hε hs s2 hs2 (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))) T' 0
      ((√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1) := by
  have hP := physRowConst_nonneg ν
  have hK1 := (EulerSum.mixed_cost_pos (ν:=ν) hc1).le
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have hdl := (EulerSum.delay193_pos hN1).le
  have hT0 : 0 ≤ (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*(κ0+κ1*N)*EulerSum.delay193 N1) := by
    positivity
  have hmono : ∀ {W : Ten J (d+3)} {B B' : ℝ},B ≤ B' → PairB hν hε hs s2 hs2 W T' 0 B →
      PairB hν hε hs s2 hs2 W T' 0 B' := fun hB hW h p τm hlo hhi hτm => (hW h p τm hlo hhi hτm).trans hB
  have e : (√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1=
      (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C1*X)*(13*κ0+κ1*(13/12*(1+N)^((12:ℝ)/13)))+
      (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13*(κ0+κ1*N)*EulerSum.delay193 N1) := by
    unfold twoWinK; ring
  rw [e]
  rcases le_or_gt N N1 with hle|hlt
  · -- the whole integral lies in the fixed window
    refine hmono (le_add_of_nonneg_right hT0) ?_
    exact pairB_new_aff hν hε hs hn s2 hs2 σ dd hc1 hN hκ0 hκ
      (fun u hu => decay1 u ⟨hu.1,hu.2.trans (by linarith)⟩) hmeet x hx wt hwt hw hX
  · set F := fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
    have hcont : Continuous F := hwt.smul (rise_term_cont hν hε hs σ dd x hx)
    have hsplit : ∫ t in (0)..N,F t=(∫ t in (0)..N1,F t)+∫ t in N1..N,F t :=
      (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)).symm
    rw [hsplit]
    refine pairB_add hν hε hs s2 hs2 ?_ (pairB_tail hν hε hs hn s2 hs2 σ dd hc hN1 hlt.le hκ0 hκ decay hmeet x hx
      wt hwt hw hX)
    refine hmono ?_ (pairB_new_aff hν hε hs hn s2 hs2 σ dd hc1 hN1 hκ0 hκ decay1 hmeet x hx wt hwt
      (fun t ht => hw t ⟨ht.1,ht.2.trans hlt.le⟩) (fun t ht => hX t ⟨ht.1,ht.2.trans hlt.le⟩))
    have : (1+N1)^((12:ℝ)/13) ≤ (1+N)^((12:ℝ)/13) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hc0 : 0 ≤ √(physRowConst ν^3)*EulerSum.mixedCost44 ν C1*X := by positivity
    gcongr

/-- **The reading of `𝒫^mY_σ` at the first level with general columns** (`ret_new_sigma` for the
columns `offCol(p_k,τ_k)`). -/
theorem ret_new_sigma_gen2 (hn : 0<n) {d : ℕ} (hd : d ≤ 1) (σ : Equiv.Perm (Fin (d+3))) (dd : J) {ι : Type*}
    [Fintype ι] {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν')
    (hτ' : ∀ ν',τ ν' ≤ τmax) (z : ι → ℤ × ℤ) (m : ℕ) {C1 C N1 N κ0 κ1 X : ℝ} (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1) (hN : 0 ≤ N)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) (N1+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t) (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    (pp : Fin 3 → Bool) (ττ : Fin 3 → I → Option I) (hττ : ∀ k,OptInj (ττ k)) :
    √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i)
      (((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))) q^2) ≤
      √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1)) := by
  set W := ((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have ec : ∀ e : Fin 2 → Fin 3,(fun k : Fin 2 => (fun (k : Fin 3) (i : I) => offCol U (pp k) (ττ k) i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun k => pp (e k)) (fun k => ττ (e k)) := fun e => by
    funext k i; exact (rdCol_zero_gen hν hε hs (fun k => pp (e k)) (fun k => ττ (e k)) k i).symm
  obtain ⟨qn,hqn⟩ := read_new_low hd σ
  obtain ⟨b,c,h1,h2,h3⟩ := fin3_other qn
  have he : Injective ![qn,b] := vec2_inj h1
  have hk0 : ∀ k,![qn,b] k ≠ c := fun k => by fin_cases k <;> simp [h2,h3]
  have hpB := pairB_two_win hν hε hs hn (firstThree d ∘ ![qn,b]) ((firstThree_inj d).comp he) σ dd hc1 hc hN1 hN hκ0 hκ decay1 decay
    ⟨0,by simpa using hqn⟩ x hx wt hwt hw hX
  have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
  have hr := hpow _ (fun k => pp (![qn,b] k)) (fun k => ττ (![qn,b] k)) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun k => hττ _)
  set Bp := (((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
      ((√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1)
  have hTW := twoWinK_nonneg ν hc1 hc hN1 hN hκ0 hκ
  have hBp : 0 ≤ Bp := mul_nonneg (by positivity) (mul_nonneg (by positivity) hTW)
  have h3' := read3_le_two (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) c ![qn,b] he hk0
    hP (fun i => offCol_sq hν hε hs _ _ i) dd W
  rw [ec ![qn,b]] at h3'
  calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) W q^2)
      ≤ √(physRowConst ν*Bp^2) := Real.sqrt_le_sqrt (h3'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hr 2) hP))
    _ = √(physRowConst ν)*Bp := by rw [Real.sqrt_mul hP,Real.sqrt_sq hBp]

set_option maxHeartbeats 800000 in
/-- **The weighted descent of a rise followed by `m` insertions at the first level**
(`new_desc_slab` with the weight `S` on every output leg). -/
theorem new_desc_slab_S2 (hn : 0<n) {d : ℕ} (hd : d ≤ 1) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C1 C N1 N κ0 κ1 X : ℝ} (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1) (hN : 0 ≤ N) (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) (N1+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ0+κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    ‖∫ t in (0)..N,wt t • descL U⁻¹ d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t)))))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*((max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*
      (√(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1))))) := by
  set P := grP U H a τ z (d+3)
  set Bσ := √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*X)*twoWinK ν C1 C N1 N κ0 κ1))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
  set E := fun (σ : Equiv.Perm (Fin (d+3))) (t : ℝ) => ex t
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  set V := fun t => prodOp (fun _ => Sw) (ex t ((P^m) (riseL U⁻¹ d (x t))))
  have hPc := grP_comm (n:=n) (M:=M) hν hε hs H a τ z (d+3)
  have hPe : ∀ t : ℝ,Commute (P^m) (ex t) := fun t => (commute_exp_smul hPc t).pow_left m
  have hpe : ∀ (p : Equiv.Perm (Fin (d+3))) (t : ℝ),Commute (permL p) (ex t) := fun p t =>
    commute_exp_smul (permL_cSum _ p) t
  have hpP : ∀ p : Equiv.Perm (Fin (d+3)),Commute (permL p) (P^m) := fun p => (permL_grP U H a τ z p).pow_right m
  have hV : Continuous V := (prodOp (fun _ => Sw)).continuous.comp
    ((exp_cont _).clm_apply ((P^m).continuous.comp ((riseL U⁻¹ d).continuous.comp hx)))
  have hE : ∀ σ,Continuous (E σ) := fun σ => rise_term_cont hν hε hs σ dd x hx
  set c0 : ℝ := -(((d:ℝ)+1)/((d+3).factorial:ℝ))
  have hVs : ∀ t,V t=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),prodOp (fun _ => Sw) ((P^m) (E σ t)) := fun t => by
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hPe t).eq
    simp only [ContinuousLinearMap.mul_apply] at h1
    simp only [V]
    rw [← h1,rise_sum U⁻¹ d dd (x t) (hsym t)]
    simp only [map_smul,map_sum,E]
    rfl
  set Yint := ∫ t in (0)..N,wt t • V t
  have e1 : (fun t => wt t • descL U⁻¹ d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t))))))=fun t => descL U⁻¹ d (wt t • V t) :=
    funext fun t => (map_smul _ _ _).symm
  rw [e1,(descL U⁻¹ d).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
  have hsY : ∀ p,permL p Yint=Yint := fun p => by
    rw [← (permL p).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [map_smul,V]
    congr 1
    rw [permL_prodOp]
    congr 1
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T ((P^m) (riseL U⁻¹ d (x t)))) (hpe p t).eq
    have h2 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hpP p).eq
    simp only [ContinuousLinearMap.mul_apply] at h1 h2
    rw [h1,h2,permL_rise]
  have hYs : Yint=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),prodOp (fun _ => Sw) ((P^m) (∫ t in (0)..N,wt t • E σ t)) := by
    have hc : ∀ σ,Continuous fun t => prodOp (fun _ => Sw) ((P^m) (wt t • E σ t)) := fun σ =>
      (prodOp (fun _ => Sw)).continuous.comp ((P^m).continuous.comp (hwt.smul (hE σ)))
    have e2 : (fun t => wt t • V t)=fun t => c0 • ∑ σ : Equiv.Perm (Fin (d+3)),prodOp (fun _ => Sw) ((P^m) (wt t • E σ t)) :=
      funext fun t => by rw [hVs,smul_comm,Finset.smul_sum]; simp only [map_smul]
    simp only [Yint,e2]
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_finset_sum fun σ _ => (hc σ).intervalIntegrable _ _]
    congr 1
    exact sum_congr rfl fun σ _ => ((prodOp (fun _ => Sw)).comp (P^m)).intervalIntegral_comp_comm
      (((hwt.smul (hE σ))).intervalIntegrable _ _)
  refine (desc_sym_le U⁻¹ d Yint hsY).trans ?_
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by exact_mod_cast (d+3).factorial_pos
  have hd1 : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  have hBσ : 0 ≤ Bσ := by
    have hTW := twoWinK_nonneg ν hc1 hc hN1 hN hκ0 hκ
    have := physRowConst_nonneg ν
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity) hTW))
  have hσ : ∀ σ : Equiv.Perm (Fin (d+3)),‖retL U⁻¹ d (prodOp (fun _ => Sw)
      ((P^m) (∫ t in (0)..N,wt t • E σ t)))‖ ≤ (max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*Bσ) := fun σ =>
    ret_S_loc hν hε hs dd hSw hCs hμs hSloc hBσ fun pp ττ hττ =>
      ret_new_sigma_gen2 hν hε hs hn hd σ dd hH hτmax a τ hτ hτ' z m hc1 hc hN1 hN hκ0 hκ decay1 decay x hx wt hwt hw hX pp ττ hττ
  have hBσ' : 0 ≤ (max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*Bσ) := by positivity
  obtain ⟨Bσ',hBdef⟩ : ∃ y,y=(max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*Bσ) := ⟨_,rfl⟩
  rw [← hBdef] at hσ hBσ'
  have hret : ‖retL U⁻¹ d Yint‖ ≤ ((d:ℝ)+1)*Bσ' := by
    rw [hYs,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hd1 hf.le)]
    calc ((d:ℝ)+1)/((d+3).factorial:ℝ)*‖∑ σ : Equiv.Perm (Fin (d+3)),retL U⁻¹ d (prodOp (fun _ => Sw)
          ((P^m) (∫ t in (0)..N,wt t • E σ t)))‖
        ≤ ((d:ℝ)+1)/((d+3).factorial:ℝ)*∑ σ : Equiv.Perm (Fin (d+3)),Bσ' := by
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun σ _ => hσ σ))
            (div_nonneg hd1 hf.le)
      _ = ((d:ℝ)+1)*Bσ' := by
          rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
            div_mul_cancel₀ _ hf.ne']
  calc (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*‖retL U⁻¹ d Yint‖
      ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*(((d:ℝ)+1)*Bσ') :=
        mul_le_mul_of_nonneg_left hret (by positivity)
    _ = _ := by rw [hBdef]; ring

/-- **The weighted descent of a first-level allocation term** (`src_alloc_slab` with the weight `S`). -/
theorem src_alloc_slab_S2 (hn : 0<n) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {b0 s C1 C N1 r κ0 κ1 Tst1 Tst : ℝ} (hb0 : b0=n*ε^2) (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1) (hr : 0 ≤ r)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1) (hTst1 : N1+(0+(m:ℝ)*(H+τmax)) ≤ Tst1) (hTst : n*r+(0+(m:ℝ)*(H+τmax)) ≤ Tst)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp)
    (hw : ∀ t ∈ Set.Icc 0 (n*r),|(b0*(t/n))^m/(m.factorial:ℝ)*Real.exp (-(s*(t/n)))*χ (r-t/n)| ≤ κ0+κ1*t)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    ‖((n:ℝ)*ε) • descL U⁻¹ 1 (prodOp (fun _ => Sw) (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) (grP U H a τ z (1+3)) b0 m
        (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) G) r))‖ ≤
      abs b0*(((((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2)*((max 1 cS)^(1+3)*((2*Cs*(2*(1+1/μs))^3)^3*
      (√(physRowConst ν)*((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst ν^3)*‖G‖)*twoWinK ν C1 C N1 (n*r) κ0 κ1)))))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set P := grP U H a τ z (1+3)
  set wt : ℝ → ℝ := fun t => (b0*(t/n))^m/(m.factorial:ℝ)*Real.exp (-(s*(t/n)))*χ (r-t/n)
  have hwt : Continuous wt :=
    ((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg))).mul
      (hχ.comp (continuous_const.sub (continuous_id.div_const _)))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=1+3) (D)ᵀ)
  set L := (descL U⁻¹ 1).comp (prodOp (fun _ => Sw))
  have key : ((n:ℝ)*ε) • descL U⁻¹ 1 (prodOp (fun _ => Sw) (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) P b0 m
      (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) G) r))=
      b0 • ∫ t in (0)..(n*r),wt t • descL U⁻¹ 1 (prodOp (fun _ => Sw) (ex t ((P^m) (riseL U⁻¹ 1 ((fun _ : ℝ => G) t))))) := by
    have eL : ∀ v,descL U⁻¹ 1 (prodOp (fun _ => Sw) v)=L v := fun v => rfl
    rw [eL,alloc_harm _ _ s b0 hn' m]
    have e1 : (fun t => ((b0*(t/n))^m/(m.factorial:ℝ)) • (Real.exp (-(s*(t/n))) •
        NormedSpace.exp (t • cSum (j:=1+3) (D)ᵀ) ((P^m) (χ (r-t/n) • (((n:ℝ)*ε) • riseL U⁻¹ 1) G))))=
        fun t => ((n:ℝ)*ε) • (wt t • ex t ((P^m) (riseL U⁻¹ 1 G))) := funext fun t => by
      simp only [map_smul,smul_smul,ContinuousLinearMap.smul_apply,wt,ex]; congr 1; ring
    rw [e1,intervalIntegral.integral_smul,map_smul,map_smul,smul_smul,smul_smul,
      ← L.intervalIntegral_comp_comm]
    · simp only [map_smul]
      congr 1
      rw [hb0]; field_simp
    · exact (hwt.smul ((exp_cont _).clm_apply continuous_const)).intervalIntegrable _ _
  rw [key,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact new_desc_slab_S2 hν hε hs hn (d:=1) le_rfl dd hH hτmax a τ hτ hτ' z m hc1 hc hN1 (by positivity) hκ0 hκ
    (fun u hu => decay1 u ⟨hu.1,hu.2.trans hTst1⟩) (fun u hu => decay u ⟨hu.1,hu.2.trans hTst⟩) (fun _ => G) continuous_const (fun _ => hG) wt hwt hw
    (fun _ _ => le_rfl) hSw hCs hμs hSloc

theorem src_work_S2 (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
    {C1 C N1 r Lχ Cχ Tst1 Tst : ℝ} (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc 0) (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1)
    (hr : 0 ≤ r) (hTst1 : N1 ≤ Tst1) (hTst : n*r+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ u ∈ Set.Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Set.Icc 0 r,|χ u| ≤ Cχ)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    inner ℝ (prodOp (fun _ => Sw) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r))
        (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))) ≤
      2*‖G‖*(abs b0*(wS cS Cs μs 1*srcK ν C1 G)*13)*χ r^2+
      (2*abs (χ r)*‖G‖*(abs b0*(wS cS Cs μs 1*srcK ν C1 G)*(13/12*(1+n*r)^((12:ℝ)/13))*(Lχ/n))+
      2*abs (χ r)*‖G‖*(abs b0*(wS cS Cs μs 1*srcK ν C G)*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1))+
      2*abs (χ r)*‖G‖*(abs b0*(wS cS Cs μs 1*srcK ν C G)*(13/12*(1+n*r)^((12:ℝ)/13))*
        (∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n)))))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  set Ka := wS cS Cs μs 1*srcK ν C G
  set Ka1 := wS cS Cs μs 1*srcK ν C1 G
  set Sa := ((1+3:ℕ):ℝ)*(∑ ν',|a ν'|)
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0 ⟨le_rfl,hr⟩)
  have hKa : 0 ≤ Ka := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    simp only [Ka,srcK,wS]; positivity
  have hKa1 : 0 ≤ Ka1 := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc1).le
    have := physRowConst_nonneg ν
    simp only [Ka1,srcK,wS]; positivity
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
  set yw := prodOp (fun _ => Sw) y with hyw
  rw [map_smul]
  -- the work identity
  have hw0 : facW 0^2=((1+3).factorial:ℝ) := facW_sq 0
  have e1 : inner ℝ (facW 0 • yw) (facW 0 • (χ r • S0))=
      -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G := by
    have hr := rise_work_fact U⁻¹ 1 G yw ((n:ℝ)*ε)
    simp only [S0,real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.smul_apply] at hr ⊢
    have : ((1+3).factorial:ℝ)=24 := by norm_num [Nat.factorial]
    have h2 : ((1+1).factorial:ℝ)=2 := by norm_num [Nat.factorial]
    rw [this,h2] at hr
    rw [this] at hw0
    have hr' : 24*(((n:ℝ)*ε)*inner ℝ yw ((riseL U⁻¹ 1) G))=-(((n:ℝ)*ε)*2)*inner ℝ ((descL U⁻¹ 1) yw) G := by
      rw [← hr]
    calc _ = χ r*(facW 0^2*(((n:ℝ)*ε)*inner ℝ yw ((riseL U⁻¹ 1) G))) := by ring
      _ = χ r*(24*(((n:ℝ)*ε)*inner ℝ yw ((riseL U⁻¹ 1) G))) := by rw [hw0]
      _ = _ := by rw [hr']; ring
  rw [e1]
  -- the descent bound
  have hD : ‖((n:ℝ)*ε) • descL U⁻¹ 1 yw‖ ≤ (abs b0*Ka1*(13*abs (χ r)+Lχ/n*(13/12*(1+n*r)^((12:ℝ)/13)))+
      abs b0*Ka*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1))+
      ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13))) := by
    rw [hyw,hy,map_sum,map_sum,smul_sum,sum_range_succ']
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)) ?_)
      (le_of_eq (add_comm _ _)))
    rotate_left
    · rw [hal 0]
      have h0 := src_alloc_slab_S2 hν hε hs hn dd hH hτmax a τ hτ hτ' z 0 (s:=sc 0) hb0 hc1 hc hN1 hr (abs_nonneg (χ r))
        (div_nonneg hL hn'.le) (by simp only [Nat.cast_zero,zero_mul,add_zero]; exact hTst1)
        (by have : (0:ℝ) ≤ (P:ℝ)*(H+τmax) := by positivity
            simp only [Nat.cast_zero,zero_mul,add_zero]; linarith) decay1 decay χ hχ G hG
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
            _ ≤ _ := by rw [one_mul]; exact h3) hSw hCs hμs hSloc
      refine h0.trans (le_of_eq ?_)
      simp only [Ka,Ka1,srcK,wS,twoWinK,pow_zero,one_mul]; ring
    · have hml : m+1 ≤ P := mem_range.mp hm
      rw [hal (m+1)]
      have hκ1 : 0 ≤ Real.exp (b0*r)*Cχ*(b0/n) := by positivity
      have h1 := src_alloc_slab_S hν hε hs hn dd hH hτmax a τ hτ hτ' z (m+1) (s:=sc 0) hb0 hc hr le_rfl hκ1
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
            _ = Real.exp (b0*r)*Cχ*(b0/n)*t := by ring) hSw hCs hμs hSloc
      refine h1.trans (le_of_eq ?_)
      simp only [Ka,srcK,wS,Sa]; ring
  have hGn := norm_nonneg G
  have hin := abs_real_inner_le_norm (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G
  have hab := neg_abs_le (inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G)
  have hχa := abs_nonneg (χ r)
  have key : -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G ≤ 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 yw‖) := by
    have : -(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G ≤ abs (-(2*χ r)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 yw) G) := le_abs_self _
    rw [abs_mul,abs_neg,abs_mul,abs_two] at this
    calc _ ≤ _ := this
      _ ≤ 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 yw‖) := by
        rw [mul_comm ‖G‖]
        exact mul_le_mul_of_nonneg_left hin (by positivity)
  refine key.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hχa) hGn)
  have hsq : abs (χ r)*abs (χ r)=χ r^2 := by rw [← abs_mul,abs_mul_self,sq]
  have e3 : 2*abs (χ r)*‖G‖*((abs b0*Ka1*(13*abs (χ r)+Lχ/n*(13/12*(1+n*r)^((12:ℝ)/13)))+
      abs b0*Ka*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1))+
      ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13))))=
      2*‖G‖*(abs b0*Ka1*13)*(abs (χ r)*abs (χ r))+
      (2*abs (χ r)*‖G‖*(abs b0*Ka1*(13/12*(1+n*r)^((12:ℝ)/13))*(Lχ/n))+
      2*abs (χ r)*‖G‖*(abs b0*Ka*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1))+
      2*abs (χ r)*‖G‖*(abs b0*Ka*(13/12*(1+n*r)^((12:ℝ)/13))*
        (∑ m ∈ range P,Sa^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))) := by
    have hsum : ∑ m ∈ range P,abs b0*Ka*Sa^(m+1)*((Real.exp (b0*r)*Cχ*(b0/n))*(13/12*(1+n*r)^((12:ℝ)/13)))=
        abs b0*Ka*(13/12*(1+n*r)^((12:ℝ)/13))*∑ m ∈ range P,Sa^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n)) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  rw [hsq] at e3
  calc 2*abs (χ r)*(‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 yw‖)=2*abs (χ r)*‖G‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 yw‖ := by ring
    _ ≤ _ := h2
    _ = _ := e3


end
end SlabHeat3D
