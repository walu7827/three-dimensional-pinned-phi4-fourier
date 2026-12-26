import SlabHeat3D.M4GrWeakSeq

/-!
# M4: le:gr-weak, second bound, along the sequence at every grade

growing.tex, le:gr-weak, second bound `|⟨x,O_j𝖢_jY⟩|\le n^{-1/2}e^{C(k+1)^5}‖Y‖` for
`‖x‖+‖Π_W𝒦^*x‖\le1`. `weak2_test_le`: by homogeneity, for every test `x` with the factor
`‖x‖+‖Π_W𝒦^*x‖`. `grWeak2_seq`: along the sequence at every grade `i+1`, `i\le m_{\rm test}+1`;
the conditions are those of `grWeak_seq`. This is the weak bound `δ` of the localization reading
(`loc_rd_slab`, via `testF_cSum`).
-/

namespace SlabHeat3D
open Filter Topology Finset Set Tensor FiniteMin Matrix Function
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) hν zero_le_one hε

set_option maxHeartbeats 4000000 in
/-- **le:gr-weak, second bound, for an arbitrary test**, by homogeneity. -/
theorem weak2_test_le {C L Cg C1 C2 : ℝ} (hc : 0<C) (hL : 0 ≤ L)
    (hCg : diagonalExponent ν 1 ≤ Cg) (hCg0 : 0 ≤ Cg) (hC1 : 1 ≤ C1)
    (hEA : ∀ k i0 h : ℕ,i0 ≤ 2*k+6 →
      weakE ν C L (gibbsRb Cg (i0+h+1)) (Real.sqrt 2) (i0+h)*(2+L) ≤
        Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2))
    (hC2 : ∀ k i : ℕ,i ≤ 2*k+6 →
      (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i ≤
        Real.exp (C2*((k:ℝ)+1)^5))
    (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {k i m : ℕ} (hi : i ≤ 2*k+4)
    (hm : (⌈10*(k:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1)
    (hlog : 20*(C1*((k:ℝ)+1)^5) ≤ Real.log n)
    (small : ε*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (hεN : 6*(ε/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1)
    (x : PS (2*(m+1)))
    (xc : (k : ℕ) → SlotArray J (2*k+2)) (hxc : ∀ k,SlotSymmetric (xc k))
    (exc : ∀ k (hk : k ≤ m),(O U (xc k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H))
    (Y : Ten J (2*(i+1)+2)) :
    |⟪(x : H),(O U (cSum (energyDriftMatrix U)ᵀ Y).ofLp).val⟫_ℝ| ≤
      (‖x‖+‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖)*((Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5))*‖Y‖ := by
  have h1 := fun (y : PS (2*(m+1))) (hy : ‖y‖ ≤ 1) (hKx : ‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) y)‖ ≤ 1)
    (xc' : (k : ℕ) → SlotArray J (2*k+2)) (hsym : ∀ k,SlotSymmetric (xc' k))
    (hex : ∀ k (hk : k ≤ m),(O U (xc' k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H)) =>
    (slab_gr_weak hν hε hs hc hL hCg hCg0 hC1 hEA hC2 hn hε' decay hi hm hlog small hεN y hy hKx xc' hsym hex Y).2
  have hA0 : 0 ≤ (Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5) := by positivity
  generalize (Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5)=A at h1 hA0 ⊢
  obtain ⟨lam,hlamd⟩ : ∃ lam,lam=‖x‖+‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖ := ⟨_,rfl⟩
  rw [← hlamd]
  have hl0 : 0 ≤ lam := by rw [hlamd]; positivity
  have hY0 := norm_nonneg Y
  refine le_of_forall_pos_lt_add fun t ht => ?_
  have htA : 0 < t/(A*‖Y‖+1) := by positivity
  have hlt : 0 < lam+t/(A*‖Y‖+1) := by linarith
  set q := lam+t/(A*‖Y‖+1) with hqd
  set y : PS (2*(m+1)) := q⁻¹ • x with hyd
  have hy : ‖y‖ ≤ 1 := by
    rw [hyd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hlt),inv_mul_le_iff₀ hlt]
    have := norm_nonneg (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))
    linarith
  have hKx : ‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) y)‖ ≤ 1 := by
    rw [hyd,map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hlt),inv_mul_le_iff₀ hlt]
    have := norm_nonneg x
    linarith
  have hsym : ∀ k,SlotSymmetric (q⁻¹ • xc k) := fun k p t => by
    simp only [Pi.smul_apply,smul_eq_mul]; rw [hxc k p t]
  have hex : ∀ k (hk : k ≤ m),(O U (q⁻¹ • xc k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H) := by
    intro k hk
    rw [slot_observable_scale,hyd,map_smul,Submodule.coe_smul,Submodule.coe_smul,← exc k hk]
  have h1 := h1 y hy hKx (fun k => q⁻¹ • xc k) hsym hex
  have e : (x : H)=q • (y : H) := by
    rw [hyd,Submodule.coe_smul,smul_smul,mul_inv_cancel₀ hlt.ne',one_smul]
  rw [e,real_inner_smul_left,abs_mul,abs_of_pos hlt]
  have hB0 : 0 ≤ A*‖Y‖ := mul_nonneg hA0 hY0
  calc q*|⟪(y : H),(O U (cSum (energyDriftMatrix U)ᵀ Y).ofLp).val⟫_ℝ| ≤ q*(A*‖Y‖) :=
        mul_le_mul_of_nonneg_left h1 hlt.le
    _ = lam*A*‖Y‖+t*(A*‖Y‖/(A*‖Y‖+1)) := by rw [hqd]; field_simp
    _ < lam*A*‖Y‖+t := by
        have : A*‖Y‖/(A*‖Y‖+1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        nlinarith

end

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **le:gr-weak, second bound, along the sequence at every grade.** -/
theorem grWeak2_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ Cw : ℝ,0 ≤ Cw ∧ ∀ᶠ k in atTop,
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (xc : (j : ℕ) → SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (xc j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable p zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
            (xc j)).val=((grV (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) ν 1 (εS k)))),
      ∀ i ≤ mTest (nS k)+1,∀ Y : Ten (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+2),
      |⟪(x : MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) ν 1 (εS k))),(slotObservable p zero_le_one (hε0 k)
          (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
          (cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Y).ofLp).val⟫_ℝ| ≤
        (‖x‖+‖projW (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖)*
        ((Real.sqrt (nS k))⁻¹*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5))*‖Y‖ := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,-,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  set C := Real.exp (c*(1+1)) with hCd
  have hC : 0 < C := Real.exp_pos _
  set L := Real.sqrt ℓ1 with hLd
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  set Cg := max (diagonalExponent ν 1) 0 with hCgd
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  obtain ⟨C1,hC1,hEA⟩ := weak_C1_exists p hC hL hCg0
  obtain ⟨C2,hC20,hC2⟩ := second_C2_exists p hL hCg0
  refine ⟨C2,hC20.le,?_⟩
  -- the eventual conditions
  have e1 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e2 := hStar_le_ev hn
  have e3 := coarse_cut11 hn (C:=20*C1) (by positivity) 1 one_pos
  have e5 := coarse_mStar_exp nS hn (C:=81*Cg) (by positivity) (1/4) (by norm_num)
  have e6 := coarse_mStar_exp nS hn (C:=1) zero_le_one (1/4) (by norm_num)
  have e7 : ∀ᶠ k in atTop,(nS k:ℝ)^(-((1:ℝ)/4)) ≤ 1/(10*(L+1)*(24/ν^4+1)) :=
    ((negl_rpow (nS:=nS) (1/4) (by norm_num)).tendsto hn).eventually (Iic_mem_nhds (by positivity))
  have e8 := npos_eventually hn
  filter_upwards [e1,e2,e3,e5,e6,e7,e8] with k h1 h2 h3 h5 h6 h7 h8
  set n := nS k
  have hn0 : (0:ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  set K := (cutDegree n:ℝ) with hKd
  have hK : 0 ≤ K := Nat.cast_nonneg _
  set m := mStar n
  -- `ε\le L/\sqrt n`
  have hεL : εS k ≤ L/Real.sqrt n := by
    rw [hLd,le_div_iff₀ (Real.sqrt_pos.2 hn0)]
    have : εS k*Real.sqrt n=Real.sqrt (εS k^2*n) := by
      rw [Real.sqrt_mul' _ hn0.le,Real.sqrt_sq (hε0 k)]
    rw [this]; exact Real.sqrt_le_sqrt (by linarith [hnε1 k])
  have hεL' : εS k ≤ L*(Real.sqrt n)⁻¹ := by rwa [← div_eq_mul_inv]
  have decay : ∀ u ∈ Icc (0:ℝ) n,positionMaximum (hartreeEnergyRoot n (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot n (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ C*(1+u)^(-((7:ℝ)/6)) := fun u hu =>
    hdec 1 zero_le_one n (MS k) (hM' k) (εS k) (hε0 k) h1 (hs k) u hu.1 (by rw [one_mul]; exact hu.2)
  have hi0 : mTest n+1 ≤ 2*cutDegree n+4 := by unfold mTest; omega
  -- `⌈10k+1000\log(2+\log n)⌉\le m+1`
  have hm : (⌈10*K+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1 := by
    have hpos : 0 < 10*K+1000*Real.log (2+Real.log n) := by
      have : 0 < Real.log (2+Real.log n) := Real.log_pos (by linarith [Real.log_natCast_nonneg n])
      positivity
    have : 1 ≤ ⌈10*K+1000*Real.log (2+Real.log n)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne,Nat.ceil_eq_zero,not_le]; exact hpos)
    have e : ⌈10*K+1000*Real.log (2+Real.log n)⌉₊=m+1 := by
      show _=mStar n+1
      unfold mStar
      rw [hKd] at this ⊢
      omega
    rw [e]; push_cast; rfl
  -- `20C_1(k+1)^5\le\log n`
  have hlog : 20*(C1*(K+1)^5) ≤ Real.log n := by
    have h := h3
    rw [Real.rpow_one,abs_of_pos (Real.exp_pos _)] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h'
    have hp : (K+1)^5 ≤ (K+1)^11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 20*C1)]
  have hq := rpow_quarter_mul_inv_sqrt hn0
  have hnq : 0 < (n:ℝ)^((1:ℝ)/4) := Real.rpow_pos_of_pos hn0 _
  have hnm : 0 ≤ (n:ℝ)^(-((1:ℝ)/4)) := (Real.rpow_pos_of_pos hn0 _).le
  have hm1 : (1:ℝ) ≤ (m:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) m; linarith
  -- the first smallness condition
  have small : εS k*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10 := by
    rw [abs_of_pos (Real.exp_pos _)] at h5
    have hb : Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ Real.exp (81*Cg*((m:ℝ)+1)^4) := by
      refine Real.exp_le_exp.2 ?_
      have : (((2*(m+1):ℕ):ℝ)+1)^4 ≤ 81*((m:ℝ)+1)^4 := by
        have h0 : (((2*(m+1):ℕ):ℝ)+1) ≤ 3*((m:ℝ)+1) := by push_cast; linarith
        calc (((2*(m+1):ℕ):ℝ)+1)^4 ≤ (3*((m:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) h0 4
          _ = _ := by ring
      nlinarith
    calc εS k*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ (L*(Real.sqrt n)⁻¹)*(n:ℝ)^((1:ℝ)/4) :=
          mul_le_mul hεL' (hb.trans h5) (Real.exp_pos _).le (by positivity)
      _ = L*(n:ℝ)^(-((1:ℝ)/4)) := by rw [← hq]; ring
      _ ≤ (L+1)*(1/(10*(L+1)*(24/ν^4+1))) := mul_le_mul (by linarith) h7 hnm (by linarith)
      _ ≤ 1/10 := by
          have : 0 < 24/ν^4 := by positivity
          rw [show (L+1)*(1/(10*(L+1)*(24/ν^4+1)))=1/(10*(24/ν^4+1)) by field_simp]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the second smallness condition
  have hεN : 6*(εS k/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),one_mul] at h6
    have hb : (((2*(m+1))^2:ℕ):ℝ) ≤ 4*(n:ℝ)^((1:ℝ)/4) := by
      have h0 : ((m:ℝ)+1)^2 ≤ ((m:ℝ)+1)^4 := pow_le_pow_right₀ hm1 (by norm_num)
      have h0' : ((m:ℝ)+1)^4 ≤ Real.exp (((m:ℝ)+1)^4) := by
        have := Real.add_one_le_exp (((m:ℝ)+1)^4); linarith
      push_cast; nlinarith
    have hν4 : 0 < ν^4 := by positivity
    calc 6*(εS k/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 6*((L*(Real.sqrt n)⁻¹)/ν^4)*(4*(n:ℝ)^((1:ℝ)/4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hεL' hν4.le) (by norm_num)) hb
            (Nat.cast_nonneg _) (by positivity)
      _ = 24/ν^4*(L*(n:ℝ)^(-((1:ℝ)/4))) := by rw [← hq]; field_simp; ring
      _ ≤ (24/ν^4+1)*((L+1)*(1/(10*(L+1)*(24/ν^4+1)))) := by
          refine mul_le_mul (by linarith) (mul_le_mul (by linarith) h7 hnm (by linarith)) (by positivity) (by positivity)
      _ ≤ 1 := by
          rw [show (24/ν^4+1)*((L+1)*(1/(10*(L+1)*(24/ν^4+1))))=1/10 by field_simp]; norm_num
  intro x xc hxc exc i hi Y
  exact weak2_test_le p (hε0 k) (hs k) hC hL (le_max_left _ _) hCg0 hC1 hEA hC2 hnN hεL decay (show i ≤ 2*cutDegree n+4 by have : i ≤ mTest n+1 := hi; omega) hm hlog
    small hεN x xc hxc exc Y

end
end SlabHeat3D
