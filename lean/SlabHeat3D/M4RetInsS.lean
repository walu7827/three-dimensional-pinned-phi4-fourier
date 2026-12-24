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



/-- The cost of the weight `S` on a return column: `(max 1 c_S)^{d+3}(2C_S(2(1+1/μ_S))^3)^3`. -/
def wS (cS Cs μs : ℝ) (d : ℕ) : ℝ := (max 1 cS)^(d+3)*(2*Cs*(2*(1+1/μs))^3)^3

/-- **A weighted term with `m+1≥1` insertions after the last rise** (`ins_alloc_slab` with the
weight `S` on every output leg). -/
theorem ins_alloc_slab_S (hn : 0<n) {d : ℕ} (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {b0 s C r B T A X Tst : ℝ} (hb0 : b0=n*ε^2) (hs0 : 0 ≤ s) (hc : 0<C)
    (hr : 0 ≤ r) (hrB : r ≤ B) (hTst : n*r+(0+((m+1:ℕ):ℝ)*(H+τmax)) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (W : ℝ → Ten J (d+1)) (hW : Continuous W) (hsym : ∀ u,SlotSymmetric (W u).ofLp)
    (hX : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ X) (hA : 0 ≤ A) (hT : n*r+(0+((m+1:ℕ):ℝ)*(H+τmax)) ≤ T)
    (hTw : ∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (W u) T A)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    ‖((n:ℝ)*ε) • descL U⁻¹ d (prodOp (fun _ => Sw) (alloc ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s • 1) (grP U H a τ z (d+3)) b0 (m+1)
        (fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (W u)) r))‖ ≤
      abs b0*Real.exp (b0*B)*(wS cS Cs μs d*insB ν n d (m+1) (∑ ν',|a ν'|) C (b0/n) X (n*r) A B) := by
  set LS := (descL U⁻¹ d).comp (prodOp (fun _ => Sw))
  rw [show ∀ v,descL U⁻¹ d (prodOp (fun _ => Sw) v)=LS v from fun v => rfl]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  set P := grP U H a τ z (d+3)
  set Cw := Real.exp (b0*B)
  have hCw : 0<Cw := Real.exp_pos _
  set c : ℝ → ℝ := fun t => (b0*(t/n))^(m+1)/((m+1).factorial:ℝ)
  set e : ℝ → ℝ := fun t => Real.exp (-(s*(t/n)))
  set x : ℝ → Ten J (d+1) := fun t => W (r-t/n)
  have hx : Continuous x := hW.comp (continuous_const.sub (continuous_id.div_const _))
  set wt : ℝ → ℝ := fun t => Cw⁻¹*(c t*e t)
  have hwt : Continuous wt := continuous_const.mul
    ((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg)))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
  have hV : Continuous fun t => LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) :=
    LS.continuous.comp ((exp_cont _).clm_apply ((P^(m+1)).continuous.comp ((riseL U⁻¹ d).continuous.comp hx)))
  have key : ((n:ℝ)*ε) • LS (alloc ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s • 1) P b0 (m+1)
      (fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (W u)) r)=
      (b0*Cw) • ∫ t in (0)..(n*r),wt t • LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) := by
    rw [alloc_harm _ _ s b0 hn' (m+1)]
    have hi : IntervalIntegrable (fun t => (c t*e t) • LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))))
        MeasureTheory.volume 0 (n*r) := ((hwt.const_smul Cw |>.congr fun t => by simp [wt,smul_eq_mul]; field_simp).smul hV).intervalIntegrable _ _
    have e1 : (fun t => ((b0*(t/n))^(m+1)/((m+1).factorial:ℝ)) • (Real.exp (-(s*(t/n))) •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) ((P^(m+1)) (((n:ℝ)*ε) • riseL U⁻¹ d (W (r-t/n))))))=
        fun t => ((n:ℝ)*ε) • ((c t*e t) • ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))) := funext fun t => by
      simp only [map_smul,smul_smul,c,e,x,ex]; congr 1; ring
    rw [e1,intervalIntegral.integral_smul,map_smul,map_smul,smul_smul,smul_smul]
    have e2 : (fun t => wt t • LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t)))))=
        fun t => Cw⁻¹ • ((c t*e t) • LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t))))) :=
      funext fun t => by simp only [wt,smul_smul]
    rw [e2,intervalIntegral.integral_smul,smul_smul,← LS.intervalIntegral_comp_comm]
    · simp only [map_smul]
      congr 1
      rw [hb0]; field_simp
    · exact (((((continuous_const.mul (continuous_id.div_const _)).pow _).div_const _).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg))).smul
        ((exp_cont _).clm_apply ((P^(m+1)).continuous.comp ((riseL U⁻¹ d).continuous.comp hx)))).intervalIntegrable _ _
  rw [key,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hCw]
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have hwb : ∀ t ∈ Set.Icc 0 (n*r),0 ≤ wt t ∧ wt t ≤ 1 ∧ wt t ≤ b0/n*t := fun t ht => by
    have hy0 : 0 ≤ b0*(t/n) := mul_nonneg hb (div_nonneg ht.1 hn'.le)
    have hyB : b0*(t/n) ≤ b0*B := by
      refine mul_le_mul_of_nonneg_left ?_ hb
      rw [div_le_iff₀ hn']; nlinarith [ht.2]
    have hc0 : 0 ≤ c t := by positivity
    have he0 : 0<e t := Real.exp_pos _
    have he1 : e t ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ s*(t/n) := mul_nonneg hs0 (div_nonneg ht.1 hn'.le)
      linarith)
    have hexp : Real.exp (b0*(t/n)) ≤ Cw := Real.exp_le_exp.2 hyB
    have hc1 : c t ≤ Cw := (Real.pow_div_factorial_le_exp _ hy0 _).trans hexp
    have hc2 : c t ≤ b0*(t/n)*Cw := (pow_fact_le hy0 (by omega)).trans (mul_le_mul_of_nonneg_left hexp hy0)
    have hce : c t*e t ≤ c t := by nlinarith
    refine ⟨by positivity,?_,?_⟩
    · show Cw⁻¹*(c t*e t) ≤ 1
      rw [inv_mul_le_iff₀ hCw]; linarith
    · show Cw⁻¹*(c t*e t) ≤ b0/n*t
      rw [inv_mul_le_iff₀ hCw]
      calc c t*e t ≤ b0*(t/n)*Cw := hce.trans hc2
        _ = Cw*(b0/n*t) := by ring
  have hI := ins_desc_slab_S hν hε hs hn dd hH hτmax a τ hτ hτ' z (m+1) hc (by positivity)
    (div_nonneg hb hn'.le) (mul_le_mul_of_nonneg_left hrB hn'.le)
    (fun u hu => decay u ⟨hu.1,hu.2.trans hTst⟩) x hx (fun t => hsym _) wt hwt
    (fun t ht => by rw [abs_of_nonneg (hwb t ht).1]; exact (hwb t ht).2.1)
    (fun t ht => by rw [abs_of_nonneg (hwb t ht).1]; exact (hwb t ht).2.2)
    (fun t ht => hX _ (mem t ht)) hA hT (fun t ht => hTw _ (mem t ht)) hSw hCs hμs hSloc
  calc abs b0*Cw*‖∫ t in (0)..(n*r),wt t • LS (ex t ((P^(m+1)) (riseL U⁻¹ d (x t))))‖
      ≤ abs b0*Cw*(wS cS Cs μs d*insB ν n d (m+1) (∑ ν',|a ν'|) C (b0/n) X (n*r) A B) := by
        gcongr
        exact le_of_le_of_eq hI (by unfold wS insB; ring)
    _ = _ := rfl


/-- The weighted return generator `6∑_hS_{≠h}(K_S(t)Φ(t)^T)_h` of the three new legs. -/
noncomputable def retG (Sw Dt : Matrix J J ℝ) (Ur : Matrix I I ℝ) (i : ℕ) (t : ℝ) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4) :=
  (6:ℝ) • ∑ h : Fin (2*i+4),prodOp (update (fun _ => Sw) h
    ((Matrix.of fun x y => newKer Ur⁻¹ (Sw*flowMat Dt t) x y : Matrix J J ℝ)*(flowMat Dt t)ᵀ))

/-- The error of `newest_gen_S`. -/
noncomputable def newErrS (n i : ℕ) (b0 s r T Zs Zd Cd C0 : ℝ) (g0 : ℝ → ℝ) (cS : ℝ) : ℝ :=
  abs (b0)*(T*(6*((2*i+4:ℕ)*(cS^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd)))))+
    3*((∫ t in T..n*r,6*((2*i+4:ℕ)*(cS^(2*i+4-1)*g0 t)))*Zs)+
    (∫ t in (0)..T,6*((2*i+4:ℕ)*(cS^(2*i+4-1)*g0 t)))*(s*T/n*Zs+T/n*Zd))

/-- **The weighted rise without insertions after it** (`zero_alloc_slab` with the weight `S`):
up to `newErrS` and the weighted old part, `nε𝖣^↓𝒮Y(r)=-b_0(∫_0^TG_S)W(r)`. -/
theorem zero_alloc_slab_S (hn : 0<n) (i : ℕ) (dd : J) {ι : Type*} [Fintype ι] (H : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {b0 s C r B T Zs Zd Cd C0 Ut R Cl κ μ X A T2 : ℝ}
    (hb0 : b0=n*ε^2) (hs0 : 0 ≤ s) (hc : 0<C) (hrB : r ≤ B) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (hU : 0 ≤ Ut) (hUN : Ut ≤ n*r) (hR : 0<R)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hcS : 0 ≤ cS) (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖(Matrix.of fun x y => newKer U⁻¹ (Sw*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (W : ℝ → Ten J (2*i+4)) (hW : Continuous W) (hsym : ∀ u,SlotSymmetric (W u).ofLp)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ Zs) (hZd : ∀ u ∈ Set.Icc 0 r,‖W u-W r‖ ≤ (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (W u)‖ ≤ Cd)
    (hX : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ X) (hA : 0 ≤ A) (hT2 : n*r ≤ T2)
    (hTw : ∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (W u) T2 A) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (alloc ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-s • 1)
        (grP U H a τ z (2*i+3+3)) b0 0 (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r))+
        b0 • (∫ t in (0)..T,retG Sw (D)ᵀ U i t) (W r)‖ ≤
      newErrS n i b0 s r T Zs Zd Cd C0 g0 cS+abs b0*(wS cS Cs μs (2*i+3)*oldB ν n (2*i+3) C R Ut Cl κ μ X A B) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have hf : Continuous fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u) :=
    continuous_const.smul ((riseL U⁻¹ (2*i+3)).continuous.comp hW)
  rw [alloc_zero _ hf]
  have h := newest_gen_S hn (energy_root_symm hν hε hs) ε b0 s i Sw hcS hSw W hW hsym hb0 hs0 hT hTN g0 hg0c hg0 hC0
    hZs hZd hZd0 hCd
  dsimp only at h
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have hx : Continuous fun t => W (r-t/n) := hW.comp (continuous_const.sub (continuous_id.div_const _))
  have hwt : Continuous fun t : ℝ => Real.exp (-(s*t/n)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _).neg
  have ho := old_part_slab_loc hν hε hs hn (d:=2*i+3) dd hc hU hUN hR (mul_le_mul_of_nonneg_left hrB hn'.le) decay
    hCl hμ hκ hloc (fun t => W (r-t/n)) hx (fun t => hsym _) (fun t => Real.exp (-(s*t/n))) hwt
    (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      have : 0 ≤ s*t/n := div_nonneg (mul_nonneg hs0 ht.1) hn'.le
      linarith)
    (fun t ht => hX _ (mem t ht)) hA hT2 (fun t ht => hTw _ (mem t ht)) hSw hCs hμs hSloc
  set Iv := ∫ t in (0)..n*r,Real.exp (-(s*t/n)) • (descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw)
      (NormedSpace.exp (t • cSum (j:=2*i+3+3) (D)ᵀ) (riseL U⁻¹ (2*i+3) (W (r-t/n)))))-
      -((6:ℝ) • WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (Sw*flowMat (D)ᵀ t) x y) (Sw*flowMat (D)ᵀ t)
        (W (r-t/n)).ofLp)))
  have hIv : ‖Iv‖ ≤ wS cS Cs μs (2*i+3)*oldB ν n (2*i+3) C R Ut Cl κ μ X A B := by
    refine le_of_le_of_eq (le_of_eq_of_le ?_ ho) (by unfold wS oldB; ring)
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_neg_eq_add]
    rfl
  set Lhs := ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (duh ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-s • 1)
    (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r))
  set Gt := (∫ t in (0)..T,retG Sw (D)ᵀ U i t) (W r)
  have e : Lhs+b0 • Gt=(Lhs-b0 • Iv+b0 • Gt)+b0 • Iv := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq_of_le rfl h) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hIv (abs_nonneg _)

/-- **le:dir-return, second line, on the recursion** (`desc_rec` with the weight `S` on every
output leg): every additive error of `desc_rec` costs at most the extra factor `wS`. -/
theorem desc_rec_S (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (i l : ℕ)
    {τmax C r B T Zs Zd Cd C0 Ut R Cl κ μ T2 Tst : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r) (hrB : r ≤ B) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (hU : 0 ≤ Ut) (hUN : Ut ≤ n*r) (hR : 0<R)
    (hTst : n*r+(l:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hcS : 0 ≤ cS) (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖(Matrix.of fun x y => newKer U⁻¹ (Sw*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤ Cd)
    (X Aa : ℕ → ℝ) (hX : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ X l')
    (hA : ∀ l',0 ≤ Aa l') (hT2 : n*r+(l:ℝ)*(H+τmax) ≤ T2)
    (hTw : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u) T2 (Aa l')) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ t in (0)..T,retG Sw (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      newErrS n i b0 (sc (i+1)) r T Zs Zd Cd C0 g0 cS+
      abs b0*(wS cS Cs μs (2*i+3)*oldB ν n (2*i+3) C R Ut Cl κ μ (X l) (Aa l) B)+
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS cS Cs μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (X (l-(m+1))) (n*r) (Aa (l-(m+1))) B) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  have hZc : ∀ i l,Continuous (Z i l) := fun i l => rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i l
  have hsym : ∀ i l u,SlotSymmetric (Z i l u).ofLp := fun i l u q y =>
    congrArg (fun W => W.ofLp y) (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i l u q)
  have hcomm : Commute ((n:ℝ) • cSum (j:=2*(i+1)+4) (D)ᵀ-sc (i+1) • 1) (grP U H a τ z (2*(i+1)+4)) := by
    have h1 := (grP_comm (n:=n) (M:=M) hν hε hs H a τ z (2*(i+1)+4)).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun T => T v) h1.eq
    simp only [ContinuousLinearMap.mul_apply] at this ⊢
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      map_sub,map_smul,this]
  have hal : Z (i+1) l r=∑ m ∈ range (l+1),alloc ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-sc (i+1) • 1)
      (grP U H a τ z (2*i+3+3)) b0 m (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (Z i (l-m) u)) r := by
    simp only [Z]
    unfold recSlab
    exact recZ_alloc _ _ _ b0 ((hχ.smul (continuous_const (y:=S0)))) i hcomm l r
  rw [hal,map_sum,map_sum,Finset.smul_sum,sum_range_succ']
  have h0 := zero_alloc_slab_S hν hε hs hn i dd H a τ z hb0 hsc hc hrB hT hTN hU hUN hR
    (fun u hu => decay u ⟨hu.1,hu.2.trans (by have : (0:ℝ) ≤ (l:ℝ)*(H+τmax) := by positivity
                                              linarith)⟩)
    hCl hμ hκ hloc hcS hSw hCs hμs hSloc g0 hg0c hg0 hC0 (Z i l) (hZc i l) (hsym i l) hZs hZd hZd0 hCd (hX l le_rfl) (hA l)
    (by have : (0:ℝ) ≤ (l:ℝ)*(H+τmax) := by positivity
        linarith) (hTw l le_rfl)
  simp only [Nat.sub_zero]
  refine (norm_add_le _ _ |>.trans' (le_of_eq (congrArg norm (add_assoc _ _ _)))).trans ?_
  rw [add_comm (newErrS _ _ _ _ _ _ _ _ _ _ _ _+_)]
  refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)) h0
  have hml : m+1 ≤ l := Nat.succ_le_of_lt (mem_range.mp hm)
  have hml' : ((m+1:ℕ):ℝ)*(H+τmax) ≤ (l:ℝ)*(H+τmax) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (by linarith [hτ'])
  have hHt : 0 ≤ H+τmax := by positivity
  exact ins_alloc_slab_S hν hε hs hn dd hH hτmax a τ hτ hτ' z m hb0 hsc hc hr hrB (by linarith) decay
    (Z i (l-(m+1))) (hZc i _) (hsym i _) (hX _ (Nat.sub_le _ _)) (hA _) (by linarith)
    (hTw _ (Nat.sub_le _ _)) hSw hCs hμs hSloc


end

end SlabHeat3D
