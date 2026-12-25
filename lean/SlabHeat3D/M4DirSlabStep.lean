import SlabHeat3D.M4DirSlabEndLevel

/-!
# M4, pr:dir-energy: one step of the slab energy

`slab_interval` with its level hypotheses supplied by `slab_levels_pt` and its endpoint hypotheses by
`end_level_lower`, `end_level_upper` (directional.tex pr:dir-energy). The weights are `c_iW_n(t)` below the
top and `c_mW_s(t)` at the top, read at remaining time `t=r_1-r`. Inputs:

* the one-level inequality of `level_slab` below the top (with rate `ξ_L≥ξ` and remainder `Rem_i(r)`)
  and at the top, the descent errors `e_l` of the returned weight (`desc_rec_all_S`), the input work and
  the last insertion, all at interior times;
* the endpoint comparison for `W_s` (`slab_ends`): `N^{W_s(t_1)}\ge q_1^j\|\hat Z\|^2-A_1`, `q_1\ge1+ξ`, and
  `N^{W_s(t_0)}\le q_0^j\|\hat Z\|^2+A_0`, `0\le q_0\le1-ξ`.

The output is the energy step
`E(r_b)\le(1-ξ)^4E(r_a)+\int_{r_a}^{r_b}(c_S+(2m+3)η)+2\sum_ie_i`, `E=\sum_i(1+ξ)^{j_i}\|\hat Z_i\|^2`, where
`e_i` collects `A_1,A_0` and the weight differences `j_i\|W_n-W_s\|c_w^{j_i-1}\|\hat Z_i\|^2` at both ends.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **One step of the slab energy.** -/
theorem slab_step (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Wn Ws Wn' Ws' : ℝ → Matrix J J ℝ) (G : ℝ → ∀ i : ℕ,Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))
    (e : ℝ → ℕ → ℕ → ℝ) (Rem : ℝ → ℕ → ℝ) (r1 : ℝ) {ξ ξL cw : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hξL : ξ ≤ ξL)
    (hcw : 0 ≤ cw) {ra rb rc : ℝ} (hab : ra ≤ rb) (cS η : ℝ → ℝ) (hcS : Continuous cS) (hη : Continuous η)
    (hsc : ∀ i,0 ≤ sc i)
    (hNc : ∀ i ∈ range (m+1),ContinuousOn (fun r => inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (Set.Icc ra rb))
    (hrca : ra ≠ rc) (hrcb : rb ≠ rc)
    (hW : ∀ r ∈ Set.Icc ra rb,r ≠ rc → (Wn (r1-r)).PosSemidef ∧ (Ws (r1-r)).PosSemidef ∧ ‖Wn (r1-r)‖ ≤ cw ∧ ‖Ws (r1-r)‖ ≤ cw)
    (hpt : ∀ r ∈ Set.Ioo ra rb,r ≠ rc →
      EDeriv Wn (Wn' r) (r1-r) ∧ EDeriv Ws (Ws' r) (r1-r) ∧ (Wn (r1-r))ᵀ=Wn (r1-r) ∧ (Ws (r1-r))ᵀ=Ws (r1-r) ∧
      (∀ i < m,∀ l ∈ range (P+1),‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3)
          (prodOp (fun _ => Ws (r1-r)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
          b0 • G r i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e r i l) ∧
      (∀ i < m,∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
        Rs ≤ b0*inner ℝ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
          (G r i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+Er →
        -∑ h,wLeg (Wn (r1-r)) h (Wn' r) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
          2*inner ℝ (prodOp (fun _ => Wn (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
          2*b0*inner ℝ (prodOp (fun _ => Wn (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+2*Rise ≤
        -ξL*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Wn (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+(Rem r i+2*(Er+Esw))) ∧
      (-∑ h,wLeg (Ws (r1-r)) h (Ws' r) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)+
          2*inner ℝ (prodOp (fun _ => Ws (r1-r)) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
            ((n:ℝ) • cSum (D)ᵀ (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))+
          2*b0*inner ℝ (prodOp (fun _ => Ws (r1-r)) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
            (grP U H a τ z (2*m+4) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)) ≤
        -ξL*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ws (r1-r)) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
            (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)+Rem r m) ∧
      (∀ i < m,Rem r i+2*(facW i*((∑ l ∈ range (P+1),e r i l)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r‖)+
        (2*(i+1)+4:ℕ)*‖Wn (r1-r)-Ws (r1-r)‖*cw^(2*(i+1)+4-1)*‖facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r‖*
          ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖) ≤ η r) ∧
      Rem r m ≤ η r ∧
      2*inner ℝ (prodOp (fun _ => if 0 < m then Wn (r1-r) else Ws (r1-r)) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r))
        (facW 0 • (χ r • S0)) ≤ cS r+η r ∧
      ∀ i ≤ m,|2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η r)
    {q1 q0 : ℝ} (hq1 : 1+ξ ≤ q1) (hq0 : 0 ≤ q0) (hq0' : q0 ≤ 1-ξ) {A1 A0 : ℕ → ℝ}
    (hA1 : ∀ i,0 ≤ A1 i) (hA0 : ∀ i,0 ≤ A0 i)
    (hend1 : ∀ i ≤ m,q1^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb‖^2-A1 i ≤
      inner ℝ (prodOp (fun _ => Ws (r1-rb)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb))
        (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb))
    (hend0 : ∀ i ≤ m,inner ℝ (prodOp (fun _ => Ws (r1-ra)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra))
        (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra) ≤
      q0^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra‖^2+A0 i) :
    ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb‖^2 ≤
      (1-ξ)^4*∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra‖^2+
      (∫ r in ra..rb,(cS r+(2*(m+1)+1)*η r))+
      2*∑ i ∈ range (m+1),(A1 i+A0 i+
        ((2*i+4:ℕ)*‖Wn (r1-rb)-Ws (r1-rb)‖*cw^(2*i+4-1)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb‖*
          ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb‖+
         (2*i+4:ℕ)*‖Wn (r1-ra)-Ws (r1-ra)‖*cw^(2*i+4-1)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra‖*
          ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra‖)) := by
  have hrb : rb ∈ Set.Icc ra rb := ⟨hab,le_rfl⟩
  have hra : ra ∈ Set.Icc ra rb := ⟨le_rfl,hab⟩
  -- the weight difference at a level, nonnegative
  have hd : ∀ (i : ℕ) (W W' : Matrix J J ℝ) (Y : Ten J (2*i+4)),
      0 ≤ (2*i+4:ℕ)*‖W-W'‖*cw^(2*i+4-1)*‖Y‖*‖Y‖ := fun i W W' Y => by positivity
  -- the weight difference of `c_iW` against `W_s`, at most that of `W_n`
  have hdW : ∀ (i : ℕ) (t : ℝ) (Y : Ten J (2*i+4)),
      (2*i+4:ℕ)*‖(if i < m then Wn t else Ws t)-Ws t‖*cw^(2*i+4-1)*‖Y‖*‖Y‖ ≤
        (2*i+4:ℕ)*‖Wn t-Ws t‖*cw^(2*i+4-1)*‖Y‖*‖Y‖ := by
    intro i t Y
    split_ifs
    · exact le_rfl
    · rw [sub_self,norm_zero]; simp only [mul_zero,zero_mul]; exact hd i _ _ Y
  refine slab_interval hν hε hs b0 H sc a τ z hχ S0 P m Wn Ws Wn' Ws' r1 hξ0 hξ1 (rc:=rc) hab cS η hcS hη hNc
    (fun r hr hrc => ⟨(hW r (Set.Ioo_subset_Icc_self hr) hrc).1,(hW r (Set.Ioo_subset_Icc_self hr) hrc).2.1⟩) ?_
    (z1:=fun i => ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb‖^2)
    (z0:=fun i => ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra‖^2) (fun i _ => sq_nonneg _) ?_ ?_
  · intro r hr hrc
    obtain ⟨hWnP,hWsP,hWn,hWs⟩ := hW r (Set.Ioo_subset_Icc_self hr) hrc
    obtain ⟨hEn,hEs,hSn,hSs,hE,hG,hT,hηl,hηm,hsrc,hlast⟩ := hpt r hr hrc
    refine ⟨hEn,hEs,hSn,hSs,?_,hsrc,hlast⟩
    refine slab_levels_pt hν hε hs b0 H sc a τ z χ S0 P m r (Wn (r1-r)) (Wn' r) (Ws (r1-r)) (Ws' r)
      (Rem r) (G r) (e r) hsc hWnP hWsP hcw hWn hWs hE ?_ ?_ hηl hηm
    · intro i hi Rise Rs Er Esw h1 h2
      have h := hG i hi Rise Rs Er Esw h1 h2
      have hN := prodOp_psd (fun _ => hWnP) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
      have hj : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξL hj) hN
      linarith only [h,this]
    · have hN := prodOp_psd (fun _ => hWsP) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)
      have hj : (0:ℝ) ≤ ((2*m+4:ℕ):ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξL hj) hN
      linarith only [hT,this]
  · intro i hi
    have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨-,-,hWnb,hWsb⟩ := hW rb hrb hrcb
    have hWb : ‖(if i < m then Wn (r1-rb) else Ws (r1-rb))‖ ≤ cw := by split_ifs <;> assumption
    have h := end_level_lower (facC_pow i) (if i < m then Wn (r1-rb) else Ws (r1-rb)) (Ws (r1-rb))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i rb) (by linarith) hq1 hcw hWb hWsb (hend1 i him)
    have h2 := hdW i (r1-rb) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb)
    have h3 := hd i (Wn (r1-ra)) (Ws (r1-ra)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)
    have h4 := hA0 i
    simp only
    linarith only [h,h2,h3,h4]
  · intro i hi
    have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨-,-,hWna,hWsa⟩ := hW ra hra hrca
    have hWa : ‖(if i < m then Wn (r1-ra) else Ws (r1-ra))‖ ≤ cw := by split_ifs <;> assumption
    have h := end_level_upper (facC_pow i) (if i < m then Wn (r1-ra) else Ws (r1-ra)) (Ws (r1-ra))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i ra) hq0 hq0' hcw hWa hWsa (hend0 i him)
    have h2 := hdW i (r1-ra) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)
    have h3 := hd i (Wn (r1-rb)) (Ws (r1-rb)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i rb)
    have h4 := hA1 i
    simp only
    linarith only [h,h2,h3,h4]

end
end SlabHeat3D
