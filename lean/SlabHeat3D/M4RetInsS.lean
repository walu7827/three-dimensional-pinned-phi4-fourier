import SlabHeat3D.M4RetOldS

/-!
# M4: le:dir-return, second line, the weighted insertion terms

directional.tex, proof of le:dir-return: "All additive errors of Lemma le:gr-identities therefore
cost at most an extra `C^j`." The descent of a rise followed by `m` insertions (`ins_desc_slab`)
with the weight `S` on every output leg: the reading bounds through the powers of `𝒫` hold for
general reading columns (`ret_pow_sigma_gen`), and the weight on the read slots is expanded in
physical columns as for the old part (`ret_S_loc`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The reading of `𝒫^mY_σ` with general columns** (`ret_pow_sigma` for general reading columns). -/
theorem ret_pow_sigma_gen (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N B T A κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ : 0 ≤ κ1) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) (hA : 0 ≤ A) (hT : N+(0+m*(H+τmax)) ≤ T)
    (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A)
    (pp : Fin 3 → Bool) (ττ : Fin 3 → I → Option I) (hττ : ∀ k,OptInj (ττ k)) :
    √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i)
      (((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))) q^2) ≤
      √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  set W := ((grP U H a τ z (d+3))^m) Y
  set S := ((d+3:ℕ):ℝ)*(∑ ν',|a ν'|)
  set Bn := κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))
  set Bo := √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have hS : 0 ≤ S := by positivity
  have hBn : 0 ≤ Bn := by positivity
  have hBo : 0 ≤ Bo := Real.sqrt_nonneg _
  have ec : ∀ e : Fin 2 → Fin 3,(fun k : Fin 2 => (fun (k : Fin 3) (i : I) => offCol U (pp k) (ττ k) i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun k => pp (e k)) (fun k => ττ (e k)) := fun e => by
    funext k i; exact (rdCol_zero_gen hν hε hs (fun k => pp (e k)) (fun k => ττ (e k)) k i).symm
  -- the bound from a pair reading
  have fin : ∀ (e : Fin 2 → Fin 3) (he : Injective e) (k0 : Fin 3) (hk0 : ∀ k,e k ≠ k0) {Bp : ℝ},
      0 ≤ Bp → ‖readML (firstThree d ∘ e) ((firstThree_inj d).comp he)
        (rdCol hν hε hs (fun _ => 0) (fun k => pp (e k)) (fun k => ττ (e k))) W‖ ≤ Bp →
      √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) W q^2) ≤
        √(physRowConst ν)*Bp := fun e he k0 hk0 Bp hBp hr => by
    have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) k0 e he hk0
      hP (fun i => offCol_sq hν hε hs _ _ i) dd W
    rw [ec e] at h3
    calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) W q^2)
        ≤ √(physRowConst ν*Bp^2) := Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hr 2) hP))
      _ = √(physRowConst ν)*Bp := by rw [Real.sqrt_mul hP,Real.sqrt_sq hBp]
  by_cases hnew : ∃ q : Fin 3,firstThree d q ∈ Set.range (riseSlots σ)
  · obtain ⟨qn,hqn⟩ := hnew
    obtain ⟨b,c,h1,h2,h3⟩ := fin3_other qn
    have he : Injective ![qn,b] := vec2_inj h1
    have hk0 : ∀ k,![qn,b] k ≠ c := fun k => by fin_cases k <;> simp [h2,h3]
    have hpB := pairB_new hν hε hs hn (firstThree d ∘ ![qn,b]) ((firstThree_inj d).comp he) σ dd hc hN hκ decay
      ⟨0,by simpa using hqn⟩ x hx wt hwt hw hX
    have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
    refine (fin _ he c hk0 (by positivity) (hpow _ (fun k => pp (![qn,b] k)) (fun k => ττ (![qn,b] k)) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun k => hττ _))).trans ?_
    gcongr
    exact le_add_of_nonneg_right hBo
  · push Not at hnew
    obtain ⟨m0,hm0⟩ := old_slot σ (hnew 0)
    obtain ⟨m1,hm1⟩ := old_slot σ (hnew 1)
    have hs2' : Injective ![m0,m1] := vec2_inj fun e01 =>
      absurd (firstThree_inj d (hm0.symm.trans (e01 ▸ hm1))) (by decide)
    have he : Injective ![(0:Fin 3),1] := vec2_inj (by decide)
    have hk0 : ∀ k,![(0:Fin 3),1] k ≠ 2 := fun k => by fin_cases k <;> decide
    have es : firstThree d ∘ ![(0:Fin 3),1]=oldSlots σ ![m0,m1] := by
      funext k; fin_cases k
      · exact hm0.symm
      · exact hm1.symm
    have hm0' : (0:ℝ) ≤ 0+m*(H+τmax) := by positivity
    have hpB := pairB_old hν hε hs hn σ ![m0,m1] hs2' dd hc hN hNB
      (fun u hu => decay u ⟨hu.1,hu.2.trans (by linarith)⟩) x hx wt hwt hw1 hA hT hTw
    have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
    have hr := hpow (fun _ => 0) (fun k => pp (![(0:Fin 3),1] k)) (fun k => ττ (![(0:Fin 3),1] k)) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun k => hττ _)
    rw [← norm_readML_congr es ((firstThree_inj d).comp he)] at hr
    refine (fin _ he 2 hk0 (by positivity) hr).trans ?_
    gcongr
    exact le_add_of_nonneg_left hBn


theorem permL_prodOp {m : ℕ} (p : Equiv.Perm (Fin m)) (Sw : Matrix J J ℝ) (W : Ten J m) :
    permL p (prodOp (fun _ => Sw) W)=prodOp (fun _ => Sw) (permL p W) := by
  ext t
  simp only [permL_apply,prodOp_apply]
  rw [← (slotPerm p).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  simp only [slotPerm,Equiv.coe_fn_mk,Function.comp]
  exact Equiv.prod_comp p (fun h => Sw (t h) (y h))

/-- **The return column of a weighted tensor**: if every reading of `W` with columns
`offCol(p_k,τ_k)` is at most `B_W`, and the rows `S^Ta_i` have local physical coefficients, then
`‖Ret 𝒮W‖≤(max 1 c_S)^{d+3}(2C_S(2(1+1/μ_S))^3)^3B_W`. -/
theorem ret_S_loc {d : ℕ} (dd : J) {Sw : Matrix J J ℝ} {cS Cs μs Bw : ℝ} (hS : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    (hBw : 0 ≤ Bw) {W : Ten J (d+3)}
    (hW : ∀ (pp : Fin 3 → Bool) (ττ : Fin 3 → I → Option I),(∀ k,OptInj (ττ k)) →
      √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) W q^2) ≤ Bw) :
    ‖retL U⁻¹ d (prodOp (fun _ => Sw) W)‖ ≤ (max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*Bw) := by
  have hUs : (U)ᵀ=U := energy_root_symm hν hε hs
  have hinv : U*(U)⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  have hmx : 0 ≤ (max 1 cS)^(d+3) := by positivity
  rw [norm_retL,return_read_sq,show (WithLp.toLp 2 (prodOp (fun _ => Sw) W).ofLp : Ten J (d+3))=
    prodOp (fun _ => Sw) W from rfl]
  have h1 := read3_prodOp (firstThree d) (firstThree_inj d) dd (fun _ i => energyPositionRow (U)⁻¹ i) hS W
  set b : Bool × Off n M → ℝ := fun m => Cs*Real.exp (-μs*(offLen m.2:ℝ))
  have h2 := read3_expand (firstThree d) (firstThree_inj d) (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i)
    (fun _ m i => offCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) i m)
    (fun _ m i => offCol U m.1 (offMap m.2) i) (fun _ m => b m) (fun _ i => off_expand U hUs hinv _ i)
    (fun _ m => by positivity) (fun _ m i => offCoef_le U _ i hCs (hSloc i) m) W
  have hbs := offCoef_sum (n:=n) (M:=M) hCs hμs
  have hb0 : 0 ≤ ∑ m,b m := sum_nonneg fun m _ => by positivity
  calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i)
        (prodOp (fun _ => Sw) W) q^2)
      ≤ √(((max 1 cS)^(d+3))^2*∑ q,read3 (firstThree d) (firstThree_inj d)
          (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) W q^2) := Real.sqrt_le_sqrt h1
    _ = (max 1 cS)^(d+3)*√(∑ q,read3 (firstThree d) (firstThree_inj d)
          (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) W q^2) := by
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hmx]
    _ ≤ (max 1 cS)^(d+3)*((∑ m,b m)^3*Bw) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hmx
        have e3 : (∑ m,b m)^3=∑ μ : Fin 3 → Bool × Off n M,∏ k,b (μ k) := by
          rw [← Fintype.piFinset_univ,← Finset.prod_univ_sum,prod_const,card_univ,Fintype.card_fin]
        rw [e3,sum_mul]
        exact sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
          (hW (fun k => (μ k).1) (fun k => offMap (μ k).2) (fun k => offMap_inj _)) (prod_nonneg fun k _ => by positivity)
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
/-- **The weighted descent of a rise followed by `m` insertions** (`ins_desc_slab` with the weight
`S` on every output leg). -/
theorem ins_desc_slab_S (hn : 0<n) {d : ℕ} (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N B T A κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ : 0 ≤ κ1) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) (hA : 0 ≤ A) (hT : N+(0+m*(H+τmax)) ≤ T)
    (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    ‖∫ t in (0)..N,wt t • descL U⁻¹ d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t)))))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*((max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*
      (√(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))))))) := by
  set P := grP U H a τ z (d+3)
  set Bσ := √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))))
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
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    positivity
  have hσ : ∀ σ : Equiv.Perm (Fin (d+3)),‖retL U⁻¹ d (prodOp (fun _ => Sw)
      ((P^m) (∫ t in (0)..N,wt t • E σ t)))‖ ≤ (max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*Bσ) := fun σ =>
    ret_S_loc hν hε hs dd hSw hCs hμs hSloc hBσ fun pp ττ hττ =>
      ret_pow_sigma_gen hν hε hs hn σ dd hH hτmax a τ hτ hτ' z m hc hN hκ hNB decay x hx wt hwt hw1 hw hX hA hT hTw
        pp ττ hττ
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


end

end SlabHeat3D
