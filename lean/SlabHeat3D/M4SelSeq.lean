import SlabHeat3D.M4GradeTrial
import SlabHeat3D.M4ZReadSeq
import SlabHeat3D.M4SlabCoarseSeq
import SlabHeat3D.M4GrWeakSeq
import SlabHeat3D.M4GradeSmall
import SlabHeat3D.M4DirWtCmp
import SlabHeat3D.M4WeakFirst

/-!
# M4: the selected drift of the test grades along the sequence

Read-back item 2, the input `hS` of `grade_trial` (growing.tex, le:gr-identities, fourth line,
`nε⟨x,O_j𝖯_jZ⟩=0` up to negligible errors): the term `3nεj!∑_th_t(E𝖯Z_i)_t` of the grade `i`.
By `sel_grade` it is at most `3j!(S_1+3|ε|S_2+|nε|\sqrt{∑h^2}ε^2ρ‖𝖯_ℝZ_i‖)`, with `S_1,S_2` the
selected-drift readings of `sel_sum_level` (the tests `h` and `∑𝖣h`).

The read window is `T=\min(r,U_*/n)` (growing.tex: "At each outermost reading cut at `U_*`").
Below `U_*/n` the level starts at zero (`rec_slab_zero`). The two-leg constants of the summed
levels come from `rec_twoRd_face` and `twoRd_slabSum`; they are `ε` times a coarse factor
(`twoA_le`), so the far part `nε·A·brk(n,U_*)` is coarse times `U_*^{-1/20}`, the window part is
`b_0U_*Φ(U_*)^3` times `d(h)\le n^{-1/2}e^{C(k+1)^5}` (le:gr-weak, `dRead_test_le`) or times `A`,
and the insertions cost `U_*/n`. The test coefficients are read from their observables
(`test_coef_le`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin Function
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

include hν hε hs in
/-- `‖𝖣_{rl}K‖\le P^2‖K‖`. -/
theorem pairD_norm_epr {j : ℕ} {r l : Fin j} (hrl : r ≠ l) (K : Ten J j) :
    ‖pairD (fun i => energyPositionRow (U)⁻¹ i) r l K‖ ≤ physRowConst ν^2*‖K‖ := by
  set s : Fin 2 → Fin j := ![r,l] with hsd
  have hs2 : Injective s := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [s]
  set L := pairD (fun i => energyPositionRow (U)⁻¹ i) r l K
  have h := pairD_read_cs s hs2 (Sum.inl (0,0)) (fun i => energyPositionRow (U)⁻¹ i) K L
  have e0 : s 0=r := rfl
  have e1 : s 1=l := rfl
  rw [e0,e1] at h
  have hK := pair_h_read hν hε hs s hs2 K
  have hL := pair_h_read hν hε hs s hs2 L
  have hP := physRowConst_nonneg ν
  have hLL : ‖L‖^2 ≤ (physRowConst ν*‖K‖)*(physRowConst ν*‖L‖) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans (h.trans (mul_le_mul hK hL (norm_nonneg _) (by positivity)))
  by_cases h0 : ‖L‖=0
  · rw [h0]; positivity
  · have hpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have : ‖L‖*‖L‖ ≤ (physRowConst ν^2*‖K‖)*‖L‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

include hν hε hs in
/-- `‖∑𝖣K‖\le\binom{k+1}2P^2‖K‖`. -/
theorem apR_norm_le {k : ℕ} (K : Ten J (k+1)) :
    ‖apR (U)⁻¹ K‖ ≤ ((k+1).choose 2:ℕ)*(physRowConst ν^2*‖K‖) := by
  unfold apR
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun s _ => pairD_norm_epr hν hε hs (legOfPair_ne s) K).trans ?_
  rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]

include hν hε hs in
/-- `‖𝖯_ℝK‖\le\binom{k+1}2P^2\cdot2β‖K‖`, `β` the drift norm. -/
theorem selR_norm_le {k : ℕ} {β : ℝ} (hβ : ‖(energyDriftMatrix (U))ᵀ‖ ≤ β) (K : Ten J (k+1)) :
    ‖selR (U) (U)⁻¹ K‖ ≤ ((k+1).choose 2:ℕ)*(physRowConst ν^2*(2*(β*‖K‖))) := by
  unfold selR
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hP := physRowConst_nonneg ν
  have hs1 : ∀ s : LegPair (k+1),‖(pairD (fun i => energyPositionRow (U)⁻¹ i) (legOfPair s 0) (legOfPair s 1)).comp
      (∑ q ∈ s.val,legOp (energyDriftMatrix (U))ᵀ q) K‖ ≤ physRowConst ν^2*(2*(β*‖K‖)) := by
    intro s
    rw [ContinuousLinearMap.comp_apply]
    refine (pairD_norm_epr hν hε hs (legOfPair_ne s) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [ContinuousLinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun q _ => (legOp_norm_mat _ q K).trans
      (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))).trans ?_
    rw [sum_const,leg_pair_card,nsmul_eq_mul]; norm_num
  refine (sum_le_sum fun s _ => hs1 s).trans ?_
  rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]

include hν hε hs in
theorem slabSum_zero (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) : slabSum hν hε hs b0 H sc a τ z χ S0 P i 0=0 := by
  unfold slabSum
  exact sum_eq_zero fun l _ => rec_slab_zero _ _ _ _ _ _ _ _ _ _ i l

include hν hε hs in
set_option maxHeartbeats 4000000 in
/-- **The two-leg constant of the summed test levels at the cut `U_*`** (`rec_twoRd_face`,
`twoRd_slabSum`). -/
theorem twoRd_test_slab (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχc : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {C B p Xχ Tst : ℝ} (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc : 0<C)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u,|χ u| ≤ Xχ) (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) {R : ℝ}
    (hR : ∀ i ≤ m,∀ l ≤ P,twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*‖G‖)*13))) ε b0 B
      (∑ ν',|a ν'|) (n*B) (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))
      (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C)
      (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖)) i l ≤ R) :
    ∀ i ≤ m,∀ r ∈ Icc 0 B,TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
      (Ustar n) (((P:ℝ)+1)*R) := by
  intro i hi r hr
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnB : 0 ≤ (n:ℝ)*B := by positivity
  have hmP : (0:ℝ) ≤ (m:ℝ)+2*P := by positivity
  have hTst0 : (n:ℝ)*B ≤ Tst := by nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hTst0⟩
  have hτ : ∀ ν',0 ≤ H+τ ν' := fun ν' => by linarith [(abs_le.1 (hτH ν')).1]
  have hτ' : ∀ ν',τ ν' ≤ H := fun ν' => (le_abs_self _).trans (hτH ν')
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0)
  have hXB : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ := fun u _ => hX u
  have hx0 : 0 ≤ x00 n ν ε C B Xχ ‖G‖ := by unfold x00; positivity
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hsc 0) hc hB hXB decayB
  set X := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖) with hXd
  have hX0 : ∀ i l,0 ≤ X i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i)
    (by rw [hb0]; positivity) hx0
  have hXb := rec_slab_coarse0_le hν hε hs m hn b0 H sc a τ z hχc S0 hsc hc hB (by rw [hb0]; positivity) hp hXB hP decayB
    hx0 h00
  have hex : ∀ i' l',∃ K,∀ u ∈ Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u‖ ≤ K := fun i' l' => by
    have hcn : Continuous fun u => ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u‖ :=
      (rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχc i' l').norm
    obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B)).exists_bound_of_continuousOn hcn.continuousOn
    exact ⟨K,fun u hu => by simpa using hK u hu⟩
  set Xt : ℕ → ℕ → ℝ := fun i' l' => if i' ≤ m then X i' l' else Classical.choose (hex i' l') with hXtd
  have hXt : ∀ u ∈ Icc 0 B,∀ i' l',‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u‖ ≤ Xt i' l' := fun u hu i' l' => by
    simp only [Xt]; split_ifs with h
    · exact hXb i' h l' u hu
    · exact Classical.choose_spec (hex i' l') u hu
  have hTw0 := rec_twoRd_face hν hε hs hn dd b0 H sc a τ z hχc G hG hc hB hH hH hτ hτ' hsc decay hXB Xt
    (fun i' l' u hu => hXt u hu i' l')
  have hcg : ∀ i' ≤ i,∀ l'',Xt i' l''=X i' l'' := fun i' hi' l'' => if_pos (hi'.trans hi)
  have hl1 : ∀ l ≤ P,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r) (Ustar n) R := by
    intro l hl
    have htw := hTw0 i l r hr
    rw [twoA_congr _ _ _ _ _ _ _ _ i (X:=Xt) (Y:=X) hcg l] at htw
    have hl' : (l:ℝ) ≤ P := by exact_mod_cast hl
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    have hH2 : 0 ≤ (n:ℝ)*B+H+H := by linarith
    have hTh : Ustar n ≤ Tst-((i:ℝ)+l+1)*(n*B+H+H) := by nlinarith
    exact twoRd_mono hν hε hs hTh (hR i hi l hl) htw
  have h := twoRd_slabSum hν hε hs b0 H sc a τ z χ S0 P i r (T:=Ustar n) (fun _ => Ustar n) (fun _ => R)
    (fun _ _ => le_rfl) hl1
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h

end slab

/-- `Φ(τ)\le C_Φ(1+τ)^3`. -/
theorem phiF_le_cube {κ μ τ : ℝ} (hκ : 0 ≤ κ) (hμ : 0<μ) (hτ : 0 ≤ τ) :
    phiF κ μ τ ≤ 4*(Real.exp 1*(4*κ/μ+4)^3+(2*(1+2/μ))^3)*(1+τ)^3 := by
  unfold phiF
  have h1 : 2*(2*(τ*κ)/μ+2) ≤ (4*κ/μ+4)*(1+τ) := by
    have : 0 ≤ κ/μ := div_nonneg hκ hμ.le
    have e : 2*(2*(τ*κ)/μ+2)=4*(κ/μ)*τ+4 := by field_simp; ring
    have e' : (4*κ/μ+4)*(1+τ)=4*(κ/μ)+4*(κ/μ)*τ+4+4*τ := by field_simp; ring
    rw [e,e']; nlinarith
  have h0 : 0 ≤ 2*(2*(τ*κ)/μ+2) := by
    have : 0 ≤ 2*(τ*κ)/μ := by positivity
    linarith
  have h3 := pow_le_pow_left₀ h0 h1 3
  have hq : (1:ℝ) ≤ (1+τ)^3 := one_le_pow₀ (by linarith)
  have hb : 0 ≤ (2*(1+2/μ))^3 := by positivity
  have he := Real.exp_pos 1
  have h3' : Real.exp 1*(2*(2*(τ*κ)/μ+2))^3 ≤ Real.exp 1*((4*κ/μ+4)^3*(1+τ)^3) := by
    rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h3 he.le
  have h4 : (2*(1+2/μ))^3 ≤ (2*(1+2/μ))^3*(1+τ)^3 := le_mul_of_one_le_right hb hq
  nlinarith

theorem win_mono {a c K2 X dh K1 Pc hh Ab φ1 φ1' φ2 φ2' t t' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hK2 : 0 ≤ K2)
    (hX : 0 ≤ X) (hdh : 0 ≤ dh) (hK1 : 0 ≤ K1) (hPc : 0 ≤ Pc) (hhh : 0 ≤ hh) (hAb : 0 ≤ Ab) (h1 : 0 ≤ φ1)
    (h1' : φ1 ≤ φ1') (h2 : 0 ≤ φ2) (h2' : φ2 ≤ φ2') (ht : 0 ≤ t) (ht' : t ≤ t') :
    a*t*(c*(K2*φ1^3*X*dh+(K1*φ2+Pc)*hh*Ab)) ≤ a*t'*(c*(K2*φ1'^3*X*dh+(K1*φ2'+Pc)*hh*Ab)) := by
  have : 0 ≤ φ1' := h1.trans h1'
  have : 0 ≤ φ2' := h2.trans h2'
  have : 0 ≤ t' := ht.trans ht'
  have : 0 ≤ a*t' := mul_nonneg ha this
  gcongr

/-- The bound of the selected drift of one summed level, at the cut `U_*`. -/
def selB (ν : ℝ) (n i : ℕ) (K1 K2 κ1 μ1 κ2 μ2 ε b0 p A X Y hn dh : ℝ) : ℝ :=
  |(n:ℝ)*ε| *((2*((2*i+3+2+1).choose 2:ℕ))*(physRowConst ν*hn*(A*brk n (Ustar n)+
    physRowConst ν*(Ustar n/n*(|b0| *(p*(X+Y)))))))+
  |(n:ℝ)*ε^2| *Ustar n*((((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ))*
    (K2*phiF κ1 μ1 (Ustar n)^3*X*dh+(K1*phiF κ2 μ2 (Ustar n)+physRowConst ν*Real.sqrt (physRowConst ν^3))*hn*
      (A*brk n 0)))

variable {ν : ℝ}

set_option maxHeartbeats 4000000 in
/-- **The selected drift of a summed level at the cut `U_*`**: `sel_sum_level` with the window
`T=\min(r,U_*/n)`; below `U_*/n` the level starts at zero. -/
theorem sel_slab (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
        {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (hS : ∀ p,permL p S0=S0) (P i : ℕ)
      {B p A X Y r : ℝ},0 ≤ sc (i+1) → 0 ≤ p → 0 ≤ A → 0 ≤ X → r ∈ Icc 0 B →
      (∀ v,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*(i+1)+4) v‖ ≤ p*‖v‖) →
      (∀ u ∈ Icc 0 B,TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P i u) (Ustar n) A ∧
        TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u) (Ustar n) A) →
      (∀ u ∈ Icc 0 B,‖slabSum hν hε hs b0 H sc a τ z χ S0 P i u‖ ≤ X ∧
        ‖slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u‖ ≤ X) →
      (∀ u ∈ Icc 0 B,‖recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs)
        (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u‖ ≤ Y) →
      ∀ h : Ten (SlabCoord (Site n M)) (2*i+3+3),
      |(n:ℝ)*ε*⟪h, selR (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)⟫_ℝ| ≤
        selB ν n i K1 K2 κ1 μ1 κ2 μ2 ε b0 p A X Y ‖h‖ (dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h) := by
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hsel⟩ := sel_sum_level hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn b0 H sc ι _ a τ z χ hχ S0 hS P i B p A X Y r hsc hp hA hX hrB hP hTw hXb hY h => ?_⟩
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hU0 := Ustar_nonneg n
  have hPc := physRowConst_nonneg ν
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY r hrB)
  have hK0 : 0 ≤ |b0| *(p*(X+Y)) := by positivity
  -- the insertions on the window
  have hint : ∀ T,0 ≤ T → T ≤ r → ∫ u in (r-T)..r,‖b0 • grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z
      (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u-recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs)
        (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)‖ ≤ T*(|b0| *(p*(X+Y))) := by
    intro T hT hTr
    have hle : ∀ u ∈ Set.uIoc (r-T) r,‖‖b0 • grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z
        (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u-recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs)
          (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)‖‖ ≤ |b0| *(p*(X+Y)) := by
      intro u hu
      rw [uIoc_of_le (by linarith)] at hu
      have huB : u ∈ Icc 0 B := ⟨by linarith [hu.1],hu.2.trans hrB.2⟩
      rw [norm_norm,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hXb u huB).2 (hY u huB))) hp)) (abs_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [sub_sub_cancel,abs_of_nonneg hT] at h1
    rw [mul_comm T]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ h1)
  have hφ := fun (κ μ : ℝ) (hκ : 0 ≤ κ) (hμ : 0<μ) => phiF_ge_one hκ hμ hU0
  have hd0 := dRead_nonneg (hartreeEnergyRoot n M hν zero_le_one hε hs) h
  have hb0' : 0 ≤ brk n 0 := brk_nonneg n le_rfl
  have hbU : 0 ≤ brk n (Ustar n) := brk_nonneg n hU0
  unfold selB
  by_cases hrT : Ustar n/n ≤ r
  · have hnT : (n:ℝ)*(Ustar n/n)=Ustar n := mul_div_cancel₀ _ hnr.ne'
    have hT0 : 0 ≤ Ustar n/n := div_nonneg hU0 hnr.le
    have hrTB : r-Ustar n/n ∈ Icc 0 B := ⟨by linarith,by linarith [hrB.2]⟩
    have hIoc : ∀ u ∈ Ioc (r-Ustar n/n) r,u ∈ Icc 0 B := fun u hu => ⟨by linarith [hu.1],hu.2.trans hrB.2⟩
    have h1 := hsel n M hε hs hn b0 H sc a τ z hχ S0 hS P i (r:=r) (T:=Ustar n/n) (Th:=Ustar n) (A:=A)
      (T0:=Ustar n) (A':=A) (X:=X) hsc hT0 hnT.le hnT.le hA hX (hTw _ hrTB).2
      (fun u hu => (hTw u (hIoc u hu)).1) (fun u hu => (hXb u (hIoc u hu)).1) h
    rw [hnT,show Ustar n/n*(n:ℝ)=Ustar n by rw [mul_comm]; exact hnT] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hint _ hT0 hrT) hPc))
        (by positivity)) (by positivity)) (abs_nonneg _)) le_rfl)
  · push Not at hrT
    have hnr' : (n:ℝ)*r ≤ Ustar n := by
      have := mul_lt_mul_of_pos_left hrT hnr
      rw [mul_div_cancel₀ _ hnr.ne'] at this; exact this.le
    have hIoc : ∀ u ∈ Ioc (r-r) r,u ∈ Icc 0 B := fun u hu => ⟨by linarith [hu.1],hu.2.trans hrB.2⟩
    have htw : TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) (r-r)) ((n:ℝ)*r) 0 := by
      rw [sub_self,slabSum_zero]; exact twoRd_zero hν hε hs _
    have h1 := hsel n M hε hs hn b0 H sc a τ z hχ S0 hS P i (r:=r) (T:=r) (Th:=(n:ℝ)*r) (A:=0)
      (T0:=Ustar n) (A':=A) (X:=X) hsc hrB.1 le_rfl hnr' hA hX htw
      (fun u hu => (hTw u (hIoc u hu)).1) (fun u hu => (hXb u (hIoc u hu)).1) h
    rw [zero_mul,zero_add] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (abs_nonneg _)) ?_)
    · have e := mul_le_mul_of_nonneg_left ((hint r hrB.1 le_rfl).trans
        (mul_le_mul_of_nonneg_right hrT.le hK0)) hPc
      nlinarith [mul_nonneg hA hbU]
    · have hr0 := hrB.1
      exact win_mono (abs_nonneg _) (by positivity) hK2 hX hd0 hK1 (by positivity) (norm_nonneg _)
        (mul_nonneg hA hb0') (by linarith [hφ κ1 μ1 hκ1 hμ1, phiF_ge_one hκ1 hμ1 (by positivity : (0:ℝ) ≤ n*r)])
        (phiF_mono hκ1 hμ1 (by positivity) hnr')
        (by linarith [phiF_ge_one hκ2 hμ2 (by positivity : (0:ℝ) ≤ n*r)]) (phiF_mono hκ2 hμ2 (by positivity) hnr')
        (by positivity) (by rw [mul_comm]; exact hnr')

section seq
variable {nS : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The two-leg constants of the test levels are `n^{-1/2}` times a coarse factor**, uniformly in
`i\le m`, `l\le P` (`twoA_le`, `pow3_exp_le2`). -/
theorem twoA_unif (hn : Tendsto nS atTop atTop) (ν : ℝ) {C1 C2 ℓ1 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hℓ : 0 ≤ ℓ1)
    (mS PS : ℕ → ℕ)
    (hmk : ∀ᶠ j in atTop,(mS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)))
    (hP : ∀ j,PS j ≤ Pstar (nS j))
    (εS BS CS pS XχS S0S GS SaS Kr0S : ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1)
    (hB0 : ∀ j,0 ≤ BS j)
    (hCp : ∀ j,0<CS j) (hC : Coarse nS CS) (hp0 : ∀ j,0 ≤ pS j) (hp : Coarse nS pS)
    (hXχ0 : ∀ j,0 ≤ XχS j) (hS00 : ∀ j,0 ≤ S0S j) (hG0 : ∀ j,0 ≤ GS j)
    (hXs : Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)))
    (hXc : Coarse nS (fun j => XχS j*S0S j/Real.sqrt (nS j))) (hGc : Coarse nS (fun j => XχS j*GS j))
    (hSa0 : ∀ j,0 ≤ SaS j)
    (hKr0 : ∀ j,0 ≤ Kr0S j)
    (hKr0e : ∀ᶠ j in atTop,Kr0S j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)))
    (hrise : ∀ᶠ j in atTop,∀ i ≤ mS j,riseK (nS j) ν (εS j) (CS j) (BS j) i ≤ Kr0S j)
    (hq : ∀ᶠ j in atTop,(nS j:ℝ)*εS j^2*pS j*BS j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))))
    (hG1 : ∀ᶠ j in atTop,∀ i' < mS j,εS j*((((2*i'+3:ℕ):ℝ)+1)*Real.sqrt ((2*(physRowConst ν*physRowConst ν)*
      (13*EulerSum.mixedCost44 ν (CS j)))*(nS j*BS j))) ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)))
    (hG2 : ∀ᶠ j in atTop,∀ i' ≤ mS j,|(nS j:ℝ)*εS j^2| *(BS j*(((2*i'+4:ℕ):ℝ)*SaS j)) ≤
      Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j)))) :
    ∃ Wt : ℕ → ℝ,Coarse nS Wt ∧ (∀ j,0 ≤ Wt j) ∧ ∀ᶠ j in atTop,∀ i ≤ mS j,∀ l ≤ PS j,
      Real.sqrt (nS j)*twoA (εS j*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j)*(XχS j*GS j)*13))) (εS j)
        ((nS j:ℝ)*εS j^2) (BS j) (SaS j) (nS j*BS j) (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (CS j)))
        (√(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j))
        (coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) ((nS j:ℝ)*εS j^2*pS j*BS j)
          (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j))) i l ≤ Wt j := by
  have hmS : Coarse nS (fun j => (mS j:ℝ)) :=
    ((Coarse.const hn C2).mul hn ((Coarse.const hn 1).add hn (coarse_k hn))).mono (by
      filter_upwards [hmk] with j h
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)]
      exact h)
  set b0S : ℕ → ℝ := fun j => (nS j:ℝ)*εS j^2 with hb0d
  have hb00 : ∀ j,0 ≤ b0S j := fun j => by simp only [b0S]; have := hε0 j; positivity
  have hb0c : Coarse nS b0S := (Coarse.const hn ℓ1).mono (Eventually.of_forall fun j => by
    rw [abs_of_nonneg (hb00 j),abs_of_nonneg hℓ]; exact hnε j)
  set E0 := 80*((C2+1)*(1+C1)) with hE0
  set EE : ℕ → ℝ := fun j => Real.exp (E0*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3)) with hEEd
  have hEE : Coarse nS EE := coarse_of_le_exp hn (C:=E0) (by positivity) (Eventually.of_forall fun j => by
      rw [abs_of_pos (Real.exp_pos _)])
  have hEE0 : ∀ j,0 ≤ EE j := fun j => (Real.exp_pos _).le
  have hq0 : ∀ j,0 ≤ b0S j*pS j*BS j := fun j => mul_nonneg (mul_nonneg (hb00 j) (hp0 j)) (hB0 j)
  set X : ℕ → ℕ → ℕ → ℝ := fun j => coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) (b0S j*pS j*BS j)
    (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)) with hXd
  set XS : ℕ → ℝ := fun j => EE j*x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) with hXSd
  have hsrc0 : ∀ j,0 ≤ x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) := fun j => by
    have := hXχ0 j; have := hG0 j; unfold x00; positivity
  have hX0 : ∀ j i l,0 ≤ X j i l := fun j => coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (hq0 j) (hsrc0 j)
  have hXS0 : ∀ j,0 ≤ XS j := fun j => mul_nonneg (hEE0 j) (hsrc0 j)
  have hXSc : Coarse nS XS := hEE.mul hn hXs
  have hXle : ∀ᶠ j in atTop,∀ i l : ℕ,i ≤ mS j → (l:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 →
      X j i l ≤ XS j := by
    filter_upwards [hKr0e,hrise,hq,hmk] with j h1 h2 h3 h4 i l hi hl
    have hi' : (i:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := (Nat.cast_le.2 hi).trans h4
    have hk' : ∀ i' < i,0 ≤ riseK (nS j) ν (εS j) (CS j) (BS j) i' ∧ riseK (nS j) ν (εS j) (CS j) (BS j) i' ≤ Kr0S j :=
      fun i' hi'' => ⟨riseK_nonneg _ _ _ _ _ _,h2 i' (by omega)⟩
    exact (coarseB_le (hq0 j) (hsrc0 j) (hKr0 j) i l hk').trans
        (pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hsrc0 j) i l hi' hl)
  set c1 : ℕ → ℝ := fun j => √(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j) with hc1d
  have hc10 : ∀ j,0 ≤ c1 j := fun j => mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (hCp j)).le
  set A00 : ℕ → ℝ := fun j => εS j*(2*(c1 j*(XχS j*GS j)*13)) with hA00d
  set Sb : ℕ → ℝ := fun j => εS j*((((2*mS j+3:ℕ):ℝ)+1)*(c1 j*XS j*13)) with hSbd
  set GGr : ℕ → ℝ := fun j => Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)) with hGGrd
  set GG : ℕ → ℝ := fun j => Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))) with hGGd
  set Kt : ℕ → ℝ := fun j => 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (CS j)) with hKtd
  have hA000 : ∀ j,0 ≤ A00 j := fun j => by
    have := hε0 j; have := hc10 j; have := hXχ0 j; have := hG0 j; simp only [A00]; positivity
  have hSb0 : ∀ j,0 ≤ Sb j := fun j => by
    have := hε0 j; have := hc10 j; have := hXS0 j; simp only [Sb]; positivity
  have hGG1 : ∀ j,1 ≤ GG j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  have hGGr1 : ∀ j,1 ≤ GGr j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  set W : ℕ → ℝ := fun j => 2*(c1 j*(XχS j*GS j)*13)+(((2*mS j+3:ℕ):ℝ)+1)*(c1 j*XS j*13) with hWd
  have hc1c : Coarse nS c1 := (Coarse.const hn _).mul hn (coarse_mixed hn ν hCp hC)
  have hm4 : Coarse nS (fun j => (((2*mS j+3:ℕ):ℝ)+1)) :=
    ((hmS.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hWc : Coarse nS W := ((Coarse.const hn 2).mul hn ((hc1c.mul hn hGc).mul hn (Coarse.const hn 13))).add hn
    (hm4.mul hn ((hc1c.mul hn hXSc).mul hn (Coarse.const hn 13)))
  have hW0 : ∀ j,0 ≤ W j := fun j => by
    have := hc10 j; have := hXχ0 j; have := hG0 j; have := hXS0 j; simp only [W]; positivity
  set E1 := 80*((C2+1)*(2+C1)) with hE1
  have hEE1 : Coarse nS (fun j => Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))) :=
    coarse_of_le_exp hn (C:=E1) (by positivity) (Eventually.of_forall fun j => by rw [abs_of_pos (Real.exp_pos _)])
  have hW' : Coarse nS (fun j => Real.sqrt ℓ1*Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j) :=
    ((Coarse.const hn _).mul hn hEE1).mul hn hWc
  refine ⟨_,hW',fun j => by have := hW0 j; positivity,?_⟩
  filter_upwards [hG1,hG2,hXle,hmk] with j g1 g2 xl h4
  intro i hi l hl
  have hl8 : (l:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 :=
    (Nat.cast_le.2 (hl.trans (hP j))).trans (Pstar_le' _)
  have hi' : (i:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := (Nat.cast_le.2 hi).trans h4
  have ht := twoA_le i l (hA000 j) (hε0 j) (hB0 j) (hSa0 j) (hc10 j) (hX0 j) (hGGr1 j) (hGG1 j) (hSb0 j)
      (fun i' hi'' => g1 i' (by omega)) (fun i' hi'' => g2 i' (by omega))
      (fun i' l'' hi'' hl'' => by
        have x := xl i' l'' (by omega) ((Nat.cast_le.2 hl'').trans hl8)
        have hc : (((2*i'+3:ℕ):ℝ)+1) ≤ (((2*mS j+3:ℕ):ℝ)+1) := by
          have : (i':ℝ) ≤ mS j := by exact_mod_cast (by omega : i' ≤ mS j)
          push_cast; linarith
        have := hε0 j; have := hc10 j; have := hX0 j i' l''
        simp only [Sb]
        gcongr) i l le_rfl le_rfl
  have p3 := pow3_exp_le2 (nS j) i l hC1 hC2 (le_trans zero_le_one (hGGr1 j))
    (le_trans zero_le_one (hGG1 j)) le_rfl le_rfl hi' hl8
  have e : A00 j+Sb j = εS j*W j := by simp only [A00,Sb,W]; ring
  have hse : Real.sqrt (nS j)*εS j ≤ Real.sqrt ℓ1 := by
    rw [← Real.sqrt_sq (hε0 j),← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (hnε j)
  have hW0' := hW0 j
  have hεj := hε0 j
  calc Real.sqrt (nS j)*twoA (A00 j) (εS j) (b0S j) (BS j) (SaS j) (nS j*BS j) (Kt j) (c1 j) (X j) i l
      ≤ Real.sqrt (nS j)*((3*GGr j)^i*(3*GG j)^l*(A00 j+Sb j)) :=
        mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
    _ = (3*GGr j)^i*(3*GG j)^l*W j*(Real.sqrt (nS j)*εS j) := by rw [e]; ring
    _ ≤ Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j*Real.sqrt ℓ1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right p3 hW0') hse (by positivity)
          (mul_nonneg (Real.exp_pos _).le hW0')
    _ = _ := by ring

end seq

set_option maxHeartbeats 8000000 in
/-- **le:gr-weak along the sequence at every grade `i+1\le m_*+2`** (`dRead_test_le`, as in
`grWeak_seq`). -/
theorem grWeak_all {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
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
      ∀ i ≤ mTest (nS k)+1,dRead (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
          (WithLp.toLp 2 (xc (i+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+2)) ≤
        (‖x‖+‖projW (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖)*
        ((Real.sqrt (nS k))⁻¹*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)) := by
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
  obtain ⟨C2,-,hC2⟩ := second_C2_exists p hL hCg0
  set Cw := Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1 with hCwd
  have hCw : 0 ≤ Cw := by
    have : 0 ≤ Real.log (15+physRowConst ν^2*Real.sqrt 2) := Real.log_nonneg (by
      have h := mul_nonneg (sq_nonneg (physRowConst ν)) (Real.sqrt_nonneg 2); linarith)
    linarith
  refine ⟨Cw,hCw,?_⟩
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
  intro x xc hxc exc i hi
  have hi' : i ≤ mTest n+1 := hi
  have hi2 : i ≤ 2*cutDegree n+4 := by unfold mTest at hi'; omega
  exact dRead_test_le p (hε0 k) (hs k) hC hL (le_max_left _ _) hCg0 hC1 hEA hC2 hnN hεL decay hi2 hm hlog small hεN
    x xc hxc exc

/-- `\binom nk\le n!`. -/
theorem choose_le_factorial (n k : ℕ) : n.choose k ≤ n.factorial := by
  by_cases hk : k ≤ n
  · have h := Nat.choose_mul_factorial_mul_factorial hk
    calc n.choose k ≤ n.choose k*k.factorial*(n-k).factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos _) |>.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
      _ = _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

theorem norm_toLp_eq {J : Type*} [Fintype J] {d : ℕ} (h : SlotArray J d) :
    ‖(WithLp.toLp 2 h : Ten J d)‖=Real.sqrt (∑ t,h t^2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact sum_congr rfl fun t _ => by rw [Real.norm_eq_abs,sq_abs]

/-- **The selected drift of one grade, combined** (`sel_grade` with the two readings, the test
coefficient read from its observable, `d(h)\le NΛ`). -/
theorem sel_combine {jf sj hn N ε nε e2 S1 S2 sn a1 a2 dh hn' dh' c2 Pc2 Λ BX : ℝ}
    (hsj : 0 ≤ sj) (hjf : jf=sj*sj) (hhn : 0 ≤ hn) (hN : 0 ≤ N) (he : 0 ≤ e2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hc2 : 0 ≤ c2) (hP2 : 0 ≤ Pc2) (hΛ : 0 ≤ Λ) (hBX : 0 ≤ BX)
    (htest : sj*hn ≤ Real.sqrt 2*N) (h1 : S1 ≤ a1*hn+a2*dh) (h2 : S2 ≤ a1*hn'+a2*dh') (hdh : dh ≤ N*Λ)
    (hhn' : hn' ≤ c2*Pc2*hn) (hdh' : dh' ≤ Pc2*hn') (hsn : 0 ≤ sn) (hsn' : sn ≤ c2*(Pc2*BX)) :
    3*jf*(S1+3*|ε| *S2+|nε| *(hn*(e2*sn))) ≤
      N*(3*(Real.sqrt 2*sj*(a1+3*|ε| *(c2*Pc2*(a1+a2*Pc2))+|nε| *e2*(c2*(Pc2*BX)))+jf*a2*Λ)) := by
  have hS2 : S2 ≤ c2*Pc2*(a1+a2*Pc2)*hn := by
    calc S2 ≤ a1*hn'+a2*dh' := h2
      _ ≤ a1*(c2*Pc2*hn)+a2*(Pc2*(c2*Pc2*hn)) := add_le_add (mul_le_mul_of_nonneg_left hhn' ha1)
          (mul_le_mul_of_nonneg_left (hdh'.trans (mul_le_mul_of_nonneg_left hhn' hP2)) ha2)
      _ = _ := by ring
  have hS1 : S1 ≤ a1*hn+a2*(N*Λ) := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdh ha2))
  have hsn2 : |nε| *(hn*(e2*sn)) ≤ |nε| *e2*(c2*(Pc2*BX))*hn := by
    have : hn*(e2*sn) ≤ hn*(e2*(c2*(Pc2*BX))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsn' he) hhn
    calc |nε| *(hn*(e2*sn)) ≤ |nε| *(hn*(e2*(c2*(Pc2*BX)))) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have h3 : 3*|ε| *S2 ≤ 3*|ε| *(c2*Pc2*(a1+a2*Pc2)*hn) := mul_le_mul_of_nonneg_left hS2 (by positivity)
  set Bk := a1+3*|ε| *(c2*Pc2*(a1+a2*Pc2))+|nε| *e2*(c2*(Pc2*BX)) with hBk
  have hB0 : 0 ≤ Bk := by simp only [Bk]; positivity
  have key : S1+3*|ε| *S2+|nε| *(hn*(e2*sn)) ≤ Bk*hn+a2*(N*Λ) := by
    simp only [Bk]; linarith
  have hjf0 : 0 ≤ jf := by rw [hjf]; positivity
  calc 3*jf*(S1+3*|ε| *S2+|nε| *(hn*(e2*sn))) ≤ 3*jf*(Bk*hn+a2*(N*Λ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 3*sj*Bk*(sj*hn)+N*(3*(jf*a2*Λ)) := by rw [hjf]; ring
    _ ≤ 3*sj*Bk*(Real.sqrt 2*N)+N*(3*(jf*a2*Λ)) :=
        add_le_add (mul_le_mul_of_nonneg_left htest (by positivity)) le_rfl
    _ = _ := by ring

/-- The coefficient of `‖h‖` in `selB`. -/
def selA1 (ν : ℝ) (n i : ℕ) (K1 κ2 μ2 ε b0 p A X Y : ℝ) : ℝ :=
  |(n:ℝ)*ε| *((2*((2*i+3+2+1).choose 2:ℕ))*(physRowConst ν*(A*brk n (Ustar n)+
    physRowConst ν*(Ustar n/n*(|b0| *(p*(X+Y)))))))+
  |(n:ℝ)*ε^2| *Ustar n*((((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ))*
    ((K1*phiF κ2 μ2 (Ustar n)+physRowConst ν*Real.sqrt (physRowConst ν^3))*(A*brk n 0)))

/-- The coefficient of `d(h)` in `selB`. -/
def selA2 (ν : ℝ) (n i : ℕ) (K2 κ1 μ1 ε X : ℝ) : ℝ :=
  |(n:ℝ)*ε^2| *Ustar n*((((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ))*(K2*phiF κ1 μ1 (Ustar n)^3*X))

theorem selB_eq (ν : ℝ) (n i : ℕ) (K1 K2 κ1 μ1 κ2 μ2 ε b0 p A X Y hn dh : ℝ) :
    selB ν n i K1 K2 κ1 μ1 κ2 μ2 ε b0 p A X Y hn dh =
      selA1 ν n i K1 κ2 μ2 ε b0 p A X Y*hn+selA2 ν n i K2 κ1 μ1 ε X*dh := by
  unfold selB selA1 selA2; ring

/-- The constant of `Φ(τ)\le C_Φ(1+τ)^3`. -/
def phiC (κ μ : ℝ) : ℝ := 4*(Real.exp 1*(4*κ/μ+4)^3+(2*(1+2/μ))^3)

theorem phiC_nonneg {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0<μ) : 0 ≤ phiC κ μ := by unfold phiC; positivity

theorem brk_zero_le (n : ℕ) : brk n 0 ≤ 2 := by
  unfold brk
  have h1 : (1+(0:ℝ))^(-((1:ℝ)/20)) = 1 := by norm_num
  have h2 : (n:ℝ)^(-((1:ℝ)/20)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [Nat.cast_zero,Real.zero_rpow (by norm_num)]; norm_num
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by norm_num)
  linarith

theorem choose_cast_le {a b : ℕ} (h : a ≤ b) : ((a.choose 2:ℕ):ℝ) ≤ ((b.choose 2:ℕ):ℝ) :=
  Nat.cast_le.2 (Nat.choose_le_choose 2 h)

set_option maxHeartbeats 1000000 in
/-- **The `‖h‖`-coefficient is coarse times `brk(n,U_*)` or `(1+U_*)^{10}/\sqrt n`.** -/
theorem selA1_le {n i jm : ℕ} (hn : 1 ≤ (n:ℝ)) {ν ε b0 ℓ1 K1 κ2 μ2 p A R P1 Wt X Y : ℝ} (hε : 0 ≤ ε)
    (hb0 : b0=n*ε^2) (hℓ : b0 ≤ ℓ1) (hK1 : 0 ≤ K1) (hκ2 : 0 ≤ κ2) (hμ2 : 0<μ2) (hp : 0 ≤ p) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hP1 : 0 ≤ P1) (hR : 0 ≤ R) (hA : A=P1*R) (hWt : Real.sqrt n*R=Wt) (hjm : 2*i+3+3 ≤ jm) :
    selA1 ν n i K1 κ2 μ2 ε b0 p A X Y ≤
      brk n (Ustar n)*(Real.sqrt b0*(2*(jm.choose 2:ℕ))*physRowConst ν*(P1*Wt))+
      (1+Ustar n)^10/Real.sqrt n*(Real.sqrt b0*(2*(jm.choose 2:ℕ))*(physRowConst ν*physRowConst ν)*
        (|b0| *(p*(X+Y)))+ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*
        ((K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(2*(P1*Wt)))) := by
  unfold selA1
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hU0 := Ustar_nonneg n
  set U := Ustar n with hUd
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hℓ0 : 0 ≤ ℓ1 := hb00.trans hℓ
  have hPc := physRowConst_nonneg ν
  have hne : |(n:ℝ)*ε| = Real.sqrt n*Real.sqrt b0 := by
    have := neps_div_sqrt n hε
    rw [div_eq_iff hs.ne'] at this; rw [this,hb0]; ring
  have hne2 : |(n:ℝ)*ε^2| = b0 := by rw [abs_of_nonneg (by positivity),hb0]
  have hc : (2*((2*i+3+2+1).choose 2:ℕ):ℝ) ≤ 2*(jm.choose 2:ℕ) := by
    have := choose_cast_le (show 2*i+3+2+1 ≤ jm by omega); linarith
  have hc' : (((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ)) ≤ (jm:ℝ)*(2*(jm.choose 2:ℕ)) := by
    have h1 : (((2*i+3:ℕ):ℝ)+1) ≤ jm := by
      have : 2*i+3+1 ≤ jm := by omega
      exact_mod_cast this
    have h2 := choose_cast_le (show 2*i+3+3 ≤ jm by omega)
    exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hφ := phiF_le_cube hκ2 hμ2 hU0
  have hφC := phiC_nonneg hκ2 hμ2
  have hV1 : (1:ℝ) ≤ (1+U)^3 := one_le_pow₀ (by linarith)
  have hKb : K1*phiF κ2 μ2 U+physRowConst ν*Real.sqrt (physRowConst ν^3) ≤
      (K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(1+U)^3 := by
    have e1 : K1*phiF κ2 μ2 U ≤ K1*phiC κ2 μ2*(1+U)^3 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hφ hK1
    have e2 : physRowConst ν*Real.sqrt (physRowConst ν^3) ≤ physRowConst ν*Real.sqrt (physRowConst ν^3)*(1+U)^3 :=
      le_mul_of_one_le_right (by positivity) hV1
    nlinarith
  have hKb0 : 0 ≤ K1*phiF κ2 μ2 U+physRowConst ν*Real.sqrt (physRowConst ν^3) := by
    have := phiF_ge_one hκ2 hμ2 hU0; positivity
  have hbrk0 := brk_zero_le n
  have hbrk00 : 0 ≤ brk n 0 := brk_nonneg n le_rfl
  have hbU := brk_nonneg n hU0
  have hR' : R = Wt/Real.sqrt n := by rw [← hWt]; field_simp
  have hWt0 : 0 ≤ Wt := by rw [← hWt]; positivity
  have hg1 : U/Real.sqrt n ≤ (1+U)^10/Real.sqrt n := by
    refine div_le_div_of_nonneg_right ?_ hs.le
    have : 1+U ≤ (1+U)^10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hg2 : U*(1+U)^3/Real.sqrt n ≤ (1+U)^10/Real.sqrt n := by
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h1 : U*(1+U)^3 ≤ (1+U)^4 := by
      have : U*(1+U)^3 ≤ (1+U)*(1+U)^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc U*(1+U)^3 ≤ (1+U)*(1+U)^3 := this
        _ = (1+U)^4 := by ring
    exact h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have e1 : Real.sqrt n*(U/n) = U/Real.sqrt n := by
    rw [eq_div_iff hs.ne']
    calc Real.sqrt n*(U/n)*Real.sqrt n = U*((Real.sqrt n*Real.sqrt n)/n) := by ring
      _ = U := by rw [Real.mul_self_sqrt hn0.le,div_self hn0.ne',mul_one]
  set c := (2*((2*i+3+2+1).choose 2:ℕ):ℝ) with hcd
  set c' := (((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ)) with hc'd
  set Kb := K1*phiF κ2 μ2 U+physRowConst ν*Real.sqrt (physRowConst ν^3) with hKbd
  set K := |b0| *(p*(X+Y)) with hKd
  have hK0 : 0 ≤ K := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  rw [hne,hne2,hA]
  have eq1 : Real.sqrt n*Real.sqrt b0*(c*(physRowConst ν*(P1*R*brk n U+physRowConst ν*(U/n*K))))+
      b0*U*(c'*(Kb*(P1*R*brk n 0))) =
      brk n U*(Real.sqrt b0*c*physRowConst ν*(P1*(Real.sqrt n*R)))+
      (Real.sqrt n*(U/n))*(Real.sqrt b0*c*(physRowConst ν*physRowConst ν)*K)+
      (U*R)*(b0*c'*Kb*brk n 0*P1) := by ring
  rw [eq1,hWt,e1,hR']
  have hUR : U*(Wt/Real.sqrt n)*(b0*c'*Kb*brk n 0*P1) ≤
      (U*(1+U)^3/Real.sqrt n)*(ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*
        ((K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(2*(P1*Wt)))) := by
    have k1 : b0*c'*Kb*brk n 0*P1 ≤ ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*
        ((K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(1+U)^3*2)*P1 := by
      refine mul_le_mul_of_nonneg_right ?_ hP1
      have q1 : b0*c' ≤ ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ))) := mul_le_mul hℓ hc' hc'0 hℓ0
      have q2 : Kb*brk n 0 ≤ (K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(1+U)^3*2 :=
        mul_le_mul hKb hbrk0 hbrk00 (hKb0.trans hKb)
      calc b0*c'*Kb*brk n 0 = (b0*c')*(Kb*brk n 0) := by ring
        _ ≤ _ := mul_le_mul q1 q2 (by positivity) (by positivity)
    have e : U*(Wt/Real.sqrt n)*(ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*
        ((K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(1+U)^3*2)*P1) =
        (U*(1+U)^3/Real.sqrt n)*(ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*
        ((K1*phiC κ2 μ2+physRowConst ν*Real.sqrt (physRowConst ν^3))*(2*(P1*Wt)))) := by ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left k1 (by positivity)
  have hT1 : brk n U*(Real.sqrt b0*c*physRowConst ν*(P1*Wt)) ≤
      brk n U*(Real.sqrt b0*(2*(jm.choose 2:ℕ))*physRowConst ν*(P1*Wt)) := by gcongr
  have hT2 : U/Real.sqrt n*(Real.sqrt b0*c*(physRowConst ν*physRowConst ν)*K) ≤
      (1+U)^10/Real.sqrt n*(Real.sqrt b0*(2*(jm.choose 2:ℕ))*(physRowConst ν*physRowConst ν)*K) :=
    mul_le_mul hg1 (by gcongr) (by positivity) (by positivity)
  have hT3 := hUR.trans (mul_le_mul_of_nonneg_right hg2 (by positivity))
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The `d(h)`-coefficient is coarse times `(1+U_*)^{10}`.** -/
theorem selA2_le {n i jm : ℕ} {ν ε ℓ1 K2 κ1 μ1 X : ℝ} (hℓ : (n:ℝ)*ε^2 ≤ ℓ1) (hK2 : 0 ≤ K2) (hκ1 : 0 ≤ κ1)
    (hμ1 : 0<μ1) (hX : 0 ≤ X) (hjm : 2*i+3+3 ≤ jm) :
    selA2 ν n i K2 κ1 μ1 ε X ≤ (1+Ustar n)^10*(ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*(K2*phiC κ1 μ1^3*X)) := by
  unfold selA2
  have hU0 := Ustar_nonneg n
  set U := Ustar n
  have hne2 : |(n:ℝ)*ε^2| ≤ ℓ1 := by rw [abs_of_nonneg (by positivity)]; exact hℓ
  have hc' : (((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ)) ≤ (jm:ℝ)*(2*(jm.choose 2:ℕ)) := by
    have h1 : (((2*i+3:ℕ):ℝ)+1) ≤ jm := by
      have : 2*i+3+1 ≤ jm := by omega
      exact_mod_cast this
    have h2 := choose_cast_le (show 2*i+3+3 ≤ jm by omega)
    exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hφ := phiF_le_cube hκ1 hμ1 hU0
  have hφ0 : 0 ≤ phiF κ1 μ1 U := (zero_le_one).trans (phiF_ge_one hκ1 hμ1 hU0)
  have hφC := phiC_nonneg hκ1 hμ1
  have h3 : phiF κ1 μ1 U^3 ≤ phiC κ1 μ1^3*(1+U)^9 := by
    have := pow_le_pow_left₀ hφ0 hφ 3
    calc phiF κ1 μ1 U^3 ≤ (phiC κ1 μ1*(1+U)^3)^3 := by unfold phiC; exact this
      _ = _ := by ring
  have hU9 : U*(1+U)^9 ≤ (1+U)^10 := by
    have : U*(1+U)^9 ≤ (1+U)*(1+U)^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc U*(1+U)^9 ≤ (1+U)*(1+U)^9 := this
      _ = _ := by ring
  have hℓ0 : 0 ≤ ℓ1 := (abs_nonneg _).trans hne2
  calc |(n:ℝ)*ε^2| *U*((((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ))*(K2*phiF κ1 μ1 U^3*X))
      ≤ ℓ1*U*((jm:ℝ)*(2*(jm.choose 2:ℕ))*(K2*(phiC κ1 μ1^3*(1+U)^9)*X)) := by gcongr
    _ = (U*(1+U)^9)*(ℓ1*((jm:ℝ)*(2*(jm.choose 2:ℕ)))*(K2*phiC κ1 μ1^3*X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hU9 (by positivity)

theorem selA1_nonneg {ν : ℝ} (n i : ℕ) {K1 κ2 μ2 ε b0 p A X Y : ℝ} (hK1 : 0 ≤ K1) (hκ2 : 0 ≤ κ2) (hμ2 : 0<μ2)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ selA1 ν n i K1 κ2 μ2 ε b0 p A X Y := by
  unfold selA1
  have hU := Ustar_nonneg n
  have h1 := brk_nonneg n hU
  have h2 := brk_nonneg n (le_refl (0:ℝ))
  have h3 := phiF_ge_one hκ2 hμ2 hU
  have h4 := physRowConst_nonneg ν
  positivity

theorem selA2_nonneg {ν : ℝ} (n i : ℕ) {K2 κ1 μ1 ε X : ℝ} (hK2 : 0 ≤ K2) (hκ1 : 0 ≤ κ1) (hμ1 : 0<μ1)
    (hX : 0 ≤ X) : 0 ≤ selA2 ν n i K2 κ1 μ1 ε X := by
  unfold selA2
  have hU := Ustar_nonneg n
  have h3 := phiF_ge_one hκ1 hμ1 hU
  positivity

/-- **The bracket of `sel_combine` by the sequence scales**: `brk(n,U_*)`, `(1+U_*)^{10}/\sqrt n`
and `ε` times coarse factors. -/
theorem sel_bracket_le {sj jf f a1 a2 ε nε e2 c2 Pc2 BX Λ bU gU T1 T2 T3 cM sb V eC L ρM : ℝ}
    (hsj0 : 0 ≤ sj) (hsj : sj ≤ f) (hjf0 : 0 ≤ jf) (hjf : jf ≤ f) (ha1 : 0 ≤ a1) (ha1' : a1 ≤ bU*T1+gU*T2)
    (ha2 : 0 ≤ a2) (ha2' : a2 ≤ V*T3) (hT3 : 0 ≤ T3) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεV : ε*V ≤ sb*gU)
    (hVΛ : V*Λ = gU*eC) (hΛ : 0 ≤ Λ) (he2 : 0 ≤ e2) (hnε : |nε| *e2 ≤ ε*(L*ρM)) (hc2 : 0 ≤ c2) (hc2' : c2 ≤ cM)
    (hP : 0 ≤ Pc2) (hBX : 0 ≤ BX) :
    3*(Real.sqrt 2*sj*(a1+3*|ε| *(c2*Pc2*(a1+a2*Pc2))+|nε| *e2*(c2*(Pc2*BX)))+jf*a2*Λ) ≤
      bU*(3*Real.sqrt 2*f*(1+3*cM*Pc2)*T1)+gU*(3*Real.sqrt 2*f*(1+3*cM*Pc2)*T2+
        9*Real.sqrt 2*f*cM*Pc2^2*sb*T3+3*f*T3*eC)+ε*(3*Real.sqrt 2*f*cM*Pc2*BX*L*ρM) := by
  have hf0 : 0 ≤ f := hsj0.trans hsj
  have hcM : 0 ≤ cM := hc2.trans hc2'
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [abs_of_nonneg hε0]
  have hec : ε*c2 ≤ cM := by nlinarith
  have k1 : sj*(1+3*ε*c2*Pc2) ≤ f*(1+3*cM*Pc2) :=
    mul_le_mul hsj (by nlinarith) (by positivity) hf0
  have t1 : sj*(1+3*ε*c2*Pc2)*a1 ≤ f*(1+3*cM*Pc2)*(bU*T1+gU*T2) :=
    mul_le_mul k1 ha1' ha1 (by positivity)
  have k2 : ε*a2 ≤ sb*gU*T3 := by
    calc ε*a2 ≤ ε*(V*T3) := mul_le_mul_of_nonneg_left ha2' hε0
      _ = (ε*V)*T3 := by ring
      _ ≤ sb*gU*T3 := mul_le_mul_of_nonneg_right hεV hT3
  have t2 : (sj*(c2*Pc2^2))*(ε*a2) ≤ (f*(cM*Pc2^2))*(sb*gU*T3) :=
    mul_le_mul (mul_le_mul hsj (mul_le_mul_of_nonneg_right hc2' (sq_nonneg _)) (by positivity) hf0) k2
      (by positivity) (by positivity)
  have t3 : (sj*(c2*(Pc2*BX)))*(|nε| *e2) ≤ (f*(cM*(Pc2*BX)))*(ε*(L*ρM)) :=
    mul_le_mul (mul_le_mul hsj (mul_le_mul_of_nonneg_right hc2' (by positivity)) (by positivity) hf0) hnε
      (by positivity) (by positivity)
  have k4 : a2*Λ ≤ T3*(gU*eC) := by
    rw [← hVΛ]
    calc a2*Λ ≤ V*T3*Λ := mul_le_mul_of_nonneg_right ha2' hΛ
      _ = T3*(V*Λ) := by ring
  have t4 : jf*(a2*Λ) ≤ f*(T3*(gU*eC)) := mul_le_mul hjf k4 (by positivity) hf0
  calc 3*(Real.sqrt 2*sj*(a1+3*ε*(c2*Pc2*(a1+a2*Pc2))+|nε| *e2*(c2*(Pc2*BX)))+jf*a2*Λ)
      = 3*Real.sqrt 2*(sj*(1+3*ε*c2*Pc2)*a1)+9*Real.sqrt 2*((sj*(c2*Pc2^2))*(ε*a2))+
        3*Real.sqrt 2*((sj*(c2*(Pc2*BX)))*(|nε| *e2))+3*(jf*(a2*Λ)) := by ring
    _ ≤ 3*Real.sqrt 2*(f*(1+3*cM*Pc2)*(bU*T1+gU*T2))+9*Real.sqrt 2*((f*(cM*Pc2^2))*(sb*gU*T3))+
        3*Real.sqrt 2*((f*(cM*(Pc2*BX)))*(ε*(L*ρM)))+3*(f*(T3*(gU*eC))) := by
      have h3 : (0:ℝ) ≤ 3*Real.sqrt 2 := by positivity
      have h9 : (0:ℝ) ≤ 9*Real.sqrt 2 := by positivity
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 h3) (mul_le_mul_of_nonneg_left t2 h9))
        (mul_le_mul_of_nonneg_left t3 h3)) (mul_le_mul_of_nonneg_left t4 (by norm_num))
    _ = _ := by ring

section seqA
variable {nS : ℕ → ℕ}

theorem negl_brkU (hn : Tendsto nS atTop atTop) : Negl nS (fun k => brk (nS k) (Ustar (nS k))) := by
  refine ((negl_rpow (nS:=nS) (1/200000) (by norm_num)).mul_coarse hn (Coarse.const hn 2)).mono ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hk
  have hk' : (1:ℝ) ≤ nS k := by exact_mod_cast hk
  have := brk_Ustar_le hk'
  rw [abs_of_nonneg (brk_nonneg _ (Ustar_nonneg _)),abs_of_nonneg (by positivity)]
  linarith

theorem negl_gU (hn : Tendsto nS atTop atTop) :
    Negl nS (fun k => (1+Ustar (nS k))^10/Real.sqrt (nS k)) := by
  refine ((negl_rpow (nS:=nS) (499/1000) (by norm_num)).mul_coarse hn (Coarse.const hn 1024)).mono ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hk
  have hn1 : (1:ℝ) ≤ nS k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < nS k := by linarith
  have hU1 : 1 ≤ Ustar (nS k) := Real.one_le_rpow hn1 (by norm_num)
  have h2 : (1+Ustar (nS k))^10 ≤ (2*Ustar (nS k))^10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have hU10 : Ustar (nS k)^10=(nS k:ℝ)^((1:ℝ)/1000) := by
    unfold Ustar; rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have h5 : (nS k:ℝ)^((1:ℝ)/1000)/Real.sqrt (nS k)=(nS k:ℝ)^(-(499/1000:ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub hn0]; norm_num
  have hs0 : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 hn0
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  calc (1+Ustar (nS k))^10/Real.sqrt (nS k) ≤ (2*Ustar (nS k))^10/Real.sqrt (nS k) :=
        div_le_div_of_nonneg_right h2 hs0.le
    _ = 1024*((nS k:ℝ)^((1:ℝ)/1000)/Real.sqrt (nS k)) := by rw [mul_pow,hU10]; ring
    _ = _ := by rw [h5]; ring

theorem coarse_expK5 (hn : Tendsto nS atTop atTop) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    Coarse nS (fun k => Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)) := by
  refine coarse_of_le_exp hn (C:=32*Cw) (by positivity) ?_
  filter_upwards [(cutDegree_seq hn).eventually (eventually_ge_atTop 1)] with k hK
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have hu := cutU_ge_one hK
  set K := (cutDegree (nS k):ℝ)
  set u := cutU (nS k)
  have a1 : (K+1)^5 ≤ (2*K)^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have a2 : K^5 ≤ K^11 := pow_le_pow_right₀ hK (by norm_num)
  have a3 : K^11 ≤ K^11*u^3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
  have : (K+1)^5 ≤ 32*(1+K^11*u^3) := by nlinarith
  nlinarith

end seqA


set_option maxHeartbeats 16000000 in
/-- **The selected-drift input `hS` of `grade_trial` is negligible along the test sequence**, at
every grade `0<i\le m_*` (read-back item 2; `sel_grade`, `sel_slab`, `test_coef_le`,
le:gr-weak). -/
theorem sel_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ eS : ℕ → ℝ,Negl nS eS ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i : ℕ,0 < i → i ≤ mTest (nS k) → ∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        {ρ : ℝ} {O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ]
          (Phase (nS k) (MS k) → ℂ)} {Q},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O (Eg (i+1)) Q →
      0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 → ρ ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))) {N : ℝ},
      ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*(i+1)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h (i+1))).val‖ ≤ N →
      ‖x‖+‖projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖ ≤ N →
      |3*(nS k:ℝ)*εS k*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
        (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) i r))).val,
        fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) i r))).2 p t⟩).val t).re)| ≤ eS k*N := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q one_pos (A:=1/aM) (by positivity)
  obtain ⟨Cg,hCg⟩ := gr_P_cost one_pos C0 hC0
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => testCL c (Hk k) (nS k) with hCLkd
  set pk : ℕ → ℝ := fun k => testp Cg (nS k) with hpkd
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost 1 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  -- the negligible bound
  obtain ⟨C1,hC1,hCL1,hCLc,hpc,-,hX1,-,hXc,hKrc,hqc,-⟩ :=
    test_scale_facts hn (ν:=1) hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk hH0 hco
  have hsa : ∀ᶠ k in atTop,sak k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))) :=
    hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by unfold Tst; rw [← Real.exp_mul,mul_comm]))
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ cutDegree (nS j) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,1 ≤ nS j := hn.eventually (eventually_ge_atTop 1)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hCLp : ∀ j,0 < testCL c (Hk j) (nS j) := fun j => lt_of_lt_of_le zero_lt_one (hCL1 j)
  have hQ : ∀ j,0 ≤ riseQ 1 (testCL c (Hk j) (nS j)) := fun j => by
    unfold riseQ; have := (mixed_cost_pos (ν:=1) (hCLp j)).le; have := physRowConst_nonneg 1; positivity
  set C2 : ℝ := ℓ1+146+C0 with hC2d
  have hneg := twoA_unif hn 1 (C1:=max C1 C2) (C2:=34) (le_max_of_le_left hC1) (by norm_num) hℓ10
    (fun j => mTest (nS j)) (fun j => Pstar (nS j)) (Eventually.of_forall fun j => mTest_lin _) (fun j => le_rfl)
    εS (fun j => testB (nS j)) (fun j => testCL c (Hk j) (nS j)) (fun j => testp Cg (nS j)) (fun _ => 1)
    (fun j => |(nS j:ℝ)*εS j| * raiseCost 1 1) (fun _ => 1) sak
    (fun j => testKr0 1 ℓ1 (testCL c (Hk j) (nS j)) (nS j))
    hε0 hnε1 hB0 hCLp hCLc (fun j => (Real.exp_pos _).le) hpc (fun _ => zero_le_one)
    (fun j => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (fun _ => zero_le_one) hX1 hXc
    ((Coarse.const hn 1).mono (Eventually.of_forall fun j => by simp))
    (fun j => sum_nonneg fun _ _ => abs_nonneg _)
    (fun j => by unfold testKr0; have := hB0 j; have := hQ j; positivity)
    (hKrc.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity)))
    ?_ (hqc.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity))) ?_ ?_
  rotate_left
  · -- the rises
    filter_upwards [eN] with j hN i hi
    exact (riseK_le (by omega) (hQ j) (hB0 j) (hnε1 j) i).trans
      (mul_le_mul_of_nonneg_right (by have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
                                      linarith) (Real.sqrt_nonneg _))
  · -- the first generator bound
    filter_upwards [hKrc,eN] with j hj hN i hi
    have hX : 0 ≤ 2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))) := by
      have := (mixed_cost_pos (ν:=1) (hCLp j)).le; have := physRowConst_nonneg 1; positivity
    have hXQ : 2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))) ≤
        riseQ 1 (testCL c (Hk j) (nS j)) := by unfold riseQ; linarith
    have e1 : εS j*Real.sqrt (2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*
        (nS j*testB (nS j))) ≤ Real.sqrt (ℓ1*riseQ 1 (testCL c (Hk j) (nS j))*testB (nS j)) := by
      rw [← Real.sqrt_sq (hε0 j),← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hb := hB0 j
      have h1 : εS j^2*(2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*
          (nS j*testB (nS j))) = ((nS j:ℝ)*εS j^2)*(2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))))*testB (nS j) := by ring
      rw [h1]
      have := mul_le_mul (hnε1 j) hXQ hX hℓ10
      exact mul_le_mul_of_nonneg_right this hb
    have hi' : (((2*i+3:ℕ):ℝ)+1) ≤ 2*(mTest (nS j):ℝ)+4 := by
      have : (i:ℝ)+1 ≤ mTest (nS j) := by exact_mod_cast hi
      push_cast; linarith
    calc εS j*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*(nS j*testB (nS j))))
        = (((2*i+3:ℕ):ℝ)+1)*(εS j*Real.sqrt (2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*(nS j*testB (nS j)))) := by ring
      _ ≤ (2*(mTest (nS j):ℝ)+4)*Real.sqrt (ℓ1*riseQ 1 (testCL c (Hk j) (nS j))*testB (nS j)) :=
          mul_le_mul hi' e1 (mul_nonneg (hε0 j) (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ _ := hj.trans (exp_mul_mono (le_max_left _ _) (by have := cutU_nonneg (nS j); positivity))
  · -- the second generator bound
    filter_upwards [hsa,eK] with j hj hK i hi
    have hu := cutU_ge_one hK
    have hP := poly_mono_29 hK hu
    set K := (cutDegree (nS j):ℝ)
    set u := cutU (nS j)
    have hK0 : 0 ≤ K := by linarith
    have hKu : K*u ≤ 1+K^2*u := by nlinarith
    have hk1 : K ≤ 1+K^2*u := by linarith [hP.2.2]
    have hb : |(nS j:ℝ)*εS j^2| ≤ ℓ1 := by rw [abs_of_nonneg (by have := hε0 j; positivity)]; exact hnε1 j
    have hB : testB (nS j) ≤ 1+K := by have := testB_le (nS j); linarith
    have hm : ((2*i+4:ℕ):ℝ) ≤ 72*(1+K) := by
      have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
      have := mTest_lin (nS j); push_cast; linarith
    have hsa0 : 0 ≤ sak j := sum_nonneg fun _ _ => abs_nonneg _
    have e1 : |(nS j:ℝ)*εS j^2| * (testB (nS j)*(((2*i+4:ℕ):ℝ)*sak j)) ≤
        ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul hb (mul_le_mul hB (mul_le_mul hm hj hsa0 (by positivity)) (by positivity)
        (by positivity)) (by have := hB0 j; positivity) hℓ10
    have f1 : ℓ1 ≤ Real.exp ℓ1 := le_exp_self_tE
    have f2 : 1+K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have f3 : 72*(1+K) ≤ Real.exp (72*(1+K)) := le_exp_self_tE
    have e2 : ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) ≤
        Real.exp ℓ1*(Real.exp K*(Real.exp (72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul f1 (mul_le_mul f2 (mul_le_mul f3 le_rfl (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add] at e2
    refine e1.trans (e2.trans (Real.exp_le_exp.2 ?_))
    have hq0 : 0 ≤ K^2*u := by positivity
    have h2 : ℓ1+(K+(72*(1+K)+C0*(K*u))) ≤ C2*(1+K^2*u) := by
      simp only [C2]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Wt,hWtc,hWt0,hWtk⟩ := hneg
  obtain ⟨Cw,hCw,hgw⟩ := grWeak_all one_pos nS MS εS hn haM hM hε0 hs hε hnε
  obtain ⟨FS,hFSc,hFS0,hFSk⟩ := slabSum_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨YS,hYSc,hYS0,hYSk⟩ := slab_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hsel⟩ := sel_slab one_pos
  let Pc := physRowConst 1
  let fk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)).factorial:ℕ):ℝ)
  let jmk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)):ℕ):ℝ)
  let cMk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)).choose 2:ℕ):ℝ)
  let sbk : ℕ → ℝ := fun k => Real.sqrt ((nS k:ℝ)*εS k^2)
  let abk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k^2|
  let P1k : ℕ → ℝ := fun k => (Pstar (nS k):ℝ)+1
  let eCk : ℕ → ℝ := fun k => Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)
  let ρMk : ℕ → ℝ := fun k => Real.exp (Cd*((mStar (nS k):ℝ)+1)^4)
  let dc := driftCost 1 1
  let T1 : ℕ → ℝ := fun k => sbk k*(2*cMk k)*Pc*(P1k k*Wt k)
  let T2 : ℕ → ℝ := fun k => sbk k*(2*cMk k)*(Pc*Pc)*(abk k*(testp Cg (nS k)*(FS k+YS k)))+
    ℓ1*(jmk k*(2*cMk k))*((K1*phiC κ2 μ2+Pc*Real.sqrt (Pc^3))*(2*(P1k k*Wt k)))
  let T3 : ℕ → ℝ := fun k => ℓ1*(jmk k*(2*cMk k))*(K2*phiC κ1 μ1^3*FS k)
  let Q1 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*(1+3*cMk k*Pc^2)*T1 k
  let Q2 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*(1+3*cMk k*Pc^2)*T2 k+
    9*Real.sqrt 2*fk k*cMk k*(Pc^2)^2*sbk k*T3 k+3*fk k*T3 k*eCk k
  let Q3 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*cMk k*Pc^2*(2*(dc*FS k))*ℓ1*ρMk k
  -- coarseness
  have cf : Coarse nS fk := (coarse_mStar_fact nS hn 0).mono (Eventually.of_forall fun k => le_of_eq (by simp [fk]))
  have cjm : Coarse nS jmk := cf.mono (Eventually.of_forall fun k => by
    simp only [jmk,fk]; rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.self_le_factorial _)
  have ccM : Coarse nS cMk := cf.mono (Eventually.of_forall fun k => by
    simp only [cMk,fk]; rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast choose_le_factorial _ _)
  have csb : Coarse nS sbk := (Coarse.const hn (Real.sqrt ℓ1)).mono (Eventually.of_forall fun k => by
    simp only [sbk]; rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hnε1 k))
  have cab : Coarse nS abk := (Coarse.const hn ℓ1).mono (Eventually.of_forall fun k => by
    simp only [abk]; rw [abs_abs,abs_of_nonneg hℓ10,abs_of_nonneg (by have := hε0 k; positivity)]
    exact hnε1 k)
  have cP1 : Coarse nS P1k := coarse_Pstar1 hn
  have ceC : Coarse nS eCk := coarse_expK5 hn hCw
  have cρM : Coarse nS ρMk := coarse_mStar_exp nS hn hCd
  have cT1 : Coarse nS T1 := ((csb.mul hn ((Coarse.const hn 2).mul hn ccM)).mul hn (Coarse.const hn Pc)).mul hn
    (cP1.mul hn hWtc)
  have cT2 : Coarse nS T2 := (((csb.mul hn ((Coarse.const hn 2).mul hn ccM)).mul hn (Coarse.const hn (Pc*Pc))).mul hn
    (cab.mul hn (hpc.mul hn (hFSc.add hn hYSc)))).add hn (((Coarse.const hn ℓ1).mul hn
      (cjm.mul hn ((Coarse.const hn 2).mul hn ccM))).mul hn ((Coarse.const hn (K1*phiC κ2 μ2+Pc*Real.sqrt (Pc^3))).mul hn
        ((Coarse.const hn 2).mul hn (cP1.mul hn hWtc))))
  have cT3 : Coarse nS T3 := ((Coarse.const hn ℓ1).mul hn (cjm.mul hn ((Coarse.const hn 2).mul hn ccM))).mul hn
    ((Coarse.const hn (K2*phiC κ1 μ1^3)).mul hn hFSc)
  have cA : Coarse nS (fun k => 1+3*cMk k*Pc^2) :=
    (Coarse.const hn 1).add hn (((Coarse.const hn 3).mul hn ccM).mul hn (Coarse.const hn (Pc^2)))
  have cQ1 : Coarse nS Q1 := (((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn cA).mul hn cT1
  have cQ2 : Coarse nS Q2 := (((((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn cA).mul hn cT2).add hn
    (((((Coarse.const hn (9*Real.sqrt 2)).mul hn cf).mul hn ccM).mul hn (Coarse.const hn ((Pc^2)^2))).mul hn csb
      |>.mul hn cT3)).add hn (((Coarse.const hn 3).mul hn cf).mul hn cT3 |>.mul hn ceC)
  have cQ3 : Coarse nS Q3 := ((((((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn ccM).mul hn
    (Coarse.const hn (Pc^2))).mul hn ((Coarse.const hn 2).mul hn ((Coarse.const hn dc).mul hn hFSc))).mul hn
      (Coarse.const hn ℓ1)).mul hn cρM
  refine ⟨fun k => brk (nS k) (Ustar (nS k))*Q1 k+(1+Ustar (nS k))^10/Real.sqrt (nS k)*Q2 k+εS k*Q3 k,
    (((negl_brkU hn).mul_coarse hn cQ1).add hn ((negl_gU hn).mul_coarse hn cQ2)).add hn
      ((negl_eps hn hℓ10 hnε1).mul_coarse hn cQ3),?_⟩
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e5 : ∀ᶠ k in atTop,εS k ≤ 1 := hε.eventually (Iic_mem_nhds one_pos)
  filter_upwards [e1,e4,e5,hdat,hWtk,hgw,hFSk,hYSk] with k h1 h4 h5 hd hWk hgk hFk hYk
  intro C hCs hC1 i hi0 hi r hr Eg ρ O Q hD hερ0 hερ hρ x h hhs hobs N hN1 hN2
  obtain ⟨i',rfl⟩ : ∃ i',i=i'+1 := ⟨i-1,by omega⟩
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  have hB1 : 1 ≤ Bk k := one_le_testB _
  have hBp : 0 < Bk k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  have hH := hH0 k
  have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec (TLk k/nS k) (by simp only [TLk]; positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
  have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith [hTst1 k])
  have hpk : ∀ i ≤ mk k,∀ v,‖grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Hk k) (a k) (τ k)
      (z k) (2*i+4) v‖ ≤ pk k*‖v‖ := by
    intro i hi v
    have hop := hCg (Tst (nS k)) h2T (a k) (τ k) (z k) (2*i+4) hsa' hτ' (nS k) (MS k) (hε0 k) (hs k)
    refine ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hop.trans ?_) (norm_nonneg _)))
    refine Real.exp_le_exp.2 ?_
    have hj : (((2*i+4:ℕ):ℝ)+1) ≤ ((2*mk k+5:ℕ):ℝ) := by
      have : 2*i+4+1 ≤ 2*mk k+5 := by omega
      exact_mod_cast this
    have hj0 : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ)+1 := by positivity
    have hm0' : 0 ≤ max Cg 0 := le_max_right _ _
    calc Cg*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) ≤ max Cg 0*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0) hlogT
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0') hlogT
  have hp0 : 0 ≤ pk k := (Real.exp_pos _).le
  have hUB : Ustar (nS k) ≤ nS k*Bk k := (Ustar_le_self hnr).trans (le_mul_of_one_le_right hnr0.le hB1)
  have hCL : 0 < CLk k := Real.exp_pos _
  have hχc : Continuous (testChi (Bk k)) :=
    continuous_iff_continuousAt.2 fun r => (testChi_hasDerivAt (Bk k) r).continuousAt
  have hmS := mTest_le (nS k)
  have hsqn : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 hnr0
  have hWk0 := hWt0 k
  have hR0 : 0 ≤ Wt k/Real.sqrt (nS k) := div_nonneg hWk0 hsqn.le
  have hTw := twoRd_test_slab one_pos (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k)
    (z k) hχc (WithLp.toLp 2 (matSlot C)) hCs (mk k) (Pk k) (C:=CLk k) (B:=Bk k) (p:=pk k) (Xχ:=1) (Tst:=TLk k) rfl hH
    hτ' (scTest_nonneg _) hCL hBp.le hp0 hpk (fun u => testChi_abs_le _ _) le_rfl decayL hUB
    (R:=Wt k/Real.sqrt (nS k)) (fun i hi l hl => by
      rw [hC1,le_div_iff₀ hsqn,mul_comm]; exact hWk i hi l hl)
  have hFk' : ∀ j ≤ mTest (nS k),∀ u ∈ Icc 0 (testB (nS k)),‖slabSum one_pos (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (Pstar (nS k)) j u‖ ≤ FS k := fun j hj u hu => by
    have := hFk (WithLp.toLp 2 (matSlot C)) hCs hC1 j hj u hu
    have h0 : (0:ℝ) ≤ Real.sqrt (nS k)*‖cSum (j:=2*j+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos
      zero_le_one (hε0 k) (hs k)))ᵀ (slabSum one_pos (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (Pstar (nS k)) j u)‖ := by positivity
    linarith
  have hYk' : ∀ u ∈ Icc 0 (testB (nS k)),‖recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (i'+1) (Pstar (nS k)) u‖ ≤ YS k := fun u hu => by
    have := hYk (WithLp.toLp 2 (matSlot C)) hCs hC1 (i'+1) hi (Pstar (nS k)) le_rfl u hu
    have h0 : (0:ℝ) ≤ Real.sqrt (nS k)*‖cSum (j:=2*(i'+1)+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos
      zero_le_one (hε0 k) (hs k)))ᵀ (recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (i'+1) (Pstar (nS k)) u)‖ := by positivity
    linarith
  have hsl := hsel (nS k) (MS k) (hε0 k) (hs k) hn0 (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k) hχc
    (src0Tr (hε0 k) (hs k) C) (src0Tr_fixed (hε0 k) (hs k) C) (Pk k) i' (B:=Bk k) (p:=pk k)
    (A:=(((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (X:=FS k) (Y:=YS k) (r:=r) (scTest_nonneg _ _) hp0
    (by positivity) (hFS0 k) hr (hpk (i'+1) hi)
    (fun u hu => ⟨hTw i' (Nat.le_of_succ_le hi) u hu,hTw (i'+1) hi u hu⟩)
    (fun u hu => ⟨hFk' i' (by omega) u hu,hFk' (i'+1) hi u hu⟩) hYk'
  have hdc : 0 ≤ dc := zero_le_one.trans (drift_cost_one zero_le_one)
  have hβ : ‖(energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)))ᵀ‖ ≤ dc := by
    rw [transpose_norm192]
    exact op192 hdc (energy_drift_bound one_pos zero_le_one (hε0 k) (hs k))
  have hPc0 : 0 ≤ Pc := physRowConst_nonneg 1
  have hFSk0 := hFS0 k
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN1
  have hΛ0 : 0 ≤ (Real.sqrt (nS k))⁻¹*eCk k := by simp only [eCk]; positivity
  have hρM : εS k*ρ ≤ εS k*ρMk k := by
    refine mul_le_mul_of_nonneg_left (hρ.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hCd))) (hε0 k)
    have : ((mTest (nS k)+3:ℕ):ℝ) ≤ (mStar (nS k):ℝ)+1 := by
      have : mTest (nS k)+3 ≤ mStar (nS k)+1 := by omega
      exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
  have hfac : ∀ q,q ≤ 2*(mStar (nS k)+1) → Real.sqrt ((q.factorial:ℕ):ℝ) ≤ fk k ∧ ((q.factorial:ℕ):ℝ) ≤ fk k := by
    intro q hq
    have h1 : (1:ℝ) ≤ ((q.factorial:ℕ):ℝ) := by exact_mod_cast Nat.factorial_pos q
    have h2 : ((q.factorial:ℕ):ℝ) ≤ fk k := by
      show ((q.factorial:ℕ):ℝ) ≤ (((2*(mStar (nS k)+1)).factorial:ℕ):ℝ)
      exact_mod_cast Nat.factorial_le hq
    refine ⟨le_trans ?_ h2,h2⟩
    calc Real.sqrt ((q.factorial:ℕ):ℝ) ≤ Real.sqrt (((q.factorial:ℕ):ℝ)*((q.factorial:ℕ):ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_mul_self (by linarith)
  obtain ⟨hsjf,-⟩ := hfac (2*(i'+1+1)+2) (by omega)
  obtain ⟨-,hjff⟩ := hfac (2*(i'+1+1)+1+1) (by omega)
  have hsb : sbk k = Real.sqrt (nS k)*εS k := by
    simp only [sbk]; rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (hε0 k)]
  have hφ1 := phiC_nonneg hκ1 hμ1
  have hφ2 := phiC_nonneg hκ2 hμ2
  have hT30 : 0 ≤ T3 k := by simp only [T3,jmk,cMk]; have := hFS0 k; positivity
  have hZ := sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
    (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) (i'+1) r)
  have hg := sel_grade hD (h (i'+1+1)) (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
    (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (i'+1) r) hZ
    (fun p t => selected_drift_symmetric _ _ (symC _ hZ).2 p t)
    (hsl (WithLp.toLp 2 (h (i'+1+1)))) (hsl (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
      (WithLp.toLp 2 (h (i'+1+1)))))
  refine hg.trans ?_
  have hcomb := sel_combine (jf:=(((2*(i'+1+1)+1+1).factorial:ℕ):ℝ))
    (sj:=Real.sqrt (((2*(i'+1+1)+2).factorial:ℕ):ℝ)) (hn:=Real.sqrt (∑ t,h (i'+1+1) t^2)) (N:=N) (ε:=εS k)
    (nε:=(nS k:ℝ)*εS k) (e2:=εS k^2*ρ)
    (a1:=selA1 1 (nS k) i' K1 κ2 μ2 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FS k) (YS k))
    (a2:=selA2 1 (nS k) i' K2 κ1 μ1 (εS k) (FS k))
    (S1:=selB 1 (nS k) i' K1 K2 κ1 μ1 κ2 μ2 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FS k) (YS k) ‖(WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3))‖ (dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3))))
    (S2:=selB 1 (nS k) i' K1 K2 κ1 μ1 κ2 μ2 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FS k) (YS k) ‖(apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3)))‖ (dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3)))))
    (dh:=dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3))) (hn':=‖(apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3)))‖) (dh':=dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+3))))
    (sn:=‖selR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (i'+1) r)‖)
    (c2:=(((2*i'+3+2+1).choose 2:ℕ):ℝ)) (Pc2:=Pc^2) (Λ:=(Real.sqrt (nS k))⁻¹*eCk k) (BX:=2*(dc*FS k))
    (Real.sqrt_nonneg _) (by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]) (Real.sqrt_nonneg _) hN0
    (by have := mul_nonneg (hε0 k) hερ0; nlinarith)
    (selA1_nonneg _ _ hK1 hκ2 hμ2 hp0 (by positivity) (hFS0 k) (hYS0 k))
    (selA2_nonneg _ _ hK2 hκ1 hμ1 (hFS0 k)) (Nat.cast_nonneg _) (by positivity) hΛ0 (by positivity)
    (test_coef_le (hε0 k) hD hερ (hhs (i'+1+1)) hN1)
    (le_of_eq (by rw [selB_eq,norm_toLp_eq])) (le_of_eq (selB_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    ((hgk x h hhs hobs (i'+1) (by omega)).trans (mul_le_mul_of_nonneg_right hN2 hΛ0))
    (by
      have := apR_norm_le one_pos (hε0 k) (hs k) (k:=2*i'+3+2) (WithLp.toLp 2 (h (i'+1+1)))
      have hnorm : ‖(WithLp.toLp 2 (h (i'+1+1)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*i'+3+2+1))‖ =
          Real.sqrt (∑ t,h (i'+1+1) t^2) := norm_toLp_eq _
      rw [hnorm] at this
      calc _ ≤ _ := this
        _ = _ := by ring)
    (dRead_le_norm one_pos (hε0 k) (hs k) _) (norm_nonneg _)
    ((selR_norm_le one_pos (hε0 k) (hs k) (k:=2*i'+3+2) hβ _).trans (by
      have hz := hFk' (i'+1) hi r hr
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz hdc) two_pos.le) (by positivity)) (Nat.cast_nonneg _)))
  refine hcomb.trans ?_
  have hbr := sel_bracket_le (sj:=Real.sqrt (((2*(i'+1+1)+2).factorial:ℕ):ℝ))
    (jf:=(((2*(i'+1+1)+1+1).factorial:ℕ):ℝ)) (ε:=εS k) (nε:=(nS k:ℝ)*εS k) (e2:=εS k^2*ρ)
    (a1:=selA1 1 (nS k) i' K1 κ2 μ2 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FS k) (YS k))
    (a2:=selA2 1 (nS k) i' K2 κ1 μ1 (εS k) (FS k))
    (c2:=(((2*i'+3+2+1).choose 2:ℕ):ℝ)) (Pc2:=Pc^2) (Λ:=(Real.sqrt (nS k))⁻¹*eCk k) (BX:=2*(dc*FS k))
    (f:=fk k) (bU:=brk (nS k) (Ustar (nS k))) (gU:=(1+Ustar (nS k))^10/Real.sqrt (nS k))
    (T1:=T1 k) (T2:=T2 k) (T3:=T3 k) (cM:=cMk k) (sb:=sbk k) (V:=(1+Ustar (nS k))^10) (eC:=eCk k) (L:=ℓ1)
    (ρM:=ρMk k) (Real.sqrt_nonneg _) hsjf (Nat.cast_nonneg _) hjff
    (selA1_nonneg _ _ hK1 hκ2 hμ2 hp0 (by positivity) (hFS0 k) (hYS0 k))
    (selA1_le (jm:=2*(mStar (nS k)+1)) hnr (hε0 k) rfl (hnε1 k) hK1 hκ2 hμ2 hp0 (hFS0 k) (hYS0 k) (by positivity) hR0 rfl
      (mul_div_cancel₀ _ hsqn.ne') (by omega))
    (selA2_nonneg _ _ hK2 hκ1 hμ1 (hFS0 k)) (selA2_le (jm:=2*(mStar (nS k)+1)) (hnε1 k) hK2 hκ1 hμ1 (hFS0 k) (by omega)) hT30 (hε0 k) h5
    (le_of_eq (by rw [hsb]; field_simp)) (by ring) hΛ0
    (by rw [show εS k^2*ρ = εS k*(εS k*ρ) by ring]; exact mul_nonneg (hε0 k) hερ0)
    (by
      calc |(nS k:ℝ)*εS k| *(εS k^2*ρ) = ((nS k:ℝ)*εS k^2)*(εS k*ρ) := by
            rw [abs_of_nonneg (by have := hε0 k; positivity)]; ring
        _ ≤ ℓ1*(εS k*ρMk k) := mul_le_mul (hnε1 k) hρM hερ0 hℓ10
        _ = _ := by ring)
    (Nat.cast_nonneg _) (choose_cast_le (a:=2*i'+3+2+1) (b:=2*(mStar (nS k)+1)) (by omega)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hbr hN0).trans (le_of_eq ?_)
  beta_reduce
  ring

end
end SlabHeat3D
