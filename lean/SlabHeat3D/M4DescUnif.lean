import SlabHeat3D.M4OldBUnif
import SlabHeat3D.M4DescSlabS

/-!
# M4: the descent errors of the slab weight, uniformly in the time

`desc_slab_S` bounds the descent at the time `r`. Collecting `newErrS_unif`, `oldB_unif`,
the monotonicity of the insertion bound (`insB_mono`), the head of the return window
(`window_head_le`) and the switch terms, the descent at every `r\in[0,B]` is at most one error
`E` which does not depend on `r` (`desc_slab_unif`). Its inputs are the bounds of the recursion on
the whole range `[0,B]`, the linear start `‖Z_{i,l'}(u)‖\le uK_{l'}` (`rec_small_r`) included.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem insB_mono (ν : ℝ) (n d m : ℕ) {Sa C κ1 X X' N N' A B : ℝ} (hSa : 0 ≤ Sa) (hc : 0<C) (hκ : 0 ≤ κ1)
    (hX0 : 0 ≤ X) (hX : X ≤ X') (hN0 : 0 ≤ N) (hN : N ≤ N') :
    insB ν n d m Sa C κ1 X N A B ≤ insB ν n d m Sa C κ1 X' N' A B := by
  unfold insB
  have hP := physRowConst_nonneg ν
  have hM := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX' : 0 ≤ X' := hX0.trans hX
  have e : (1+N)^((12:ℝ)/13) ≤ (1+N')^((12:ℝ)/13) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have q : κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13)) ≤
      κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X')*(13/12*(1+N')^((12:ℝ)/13)) := by
    have : 0 ≤ (1+N)^((12:ℝ)/13) := Real.rpow_nonneg (by linarith) _
    gcongr
  have : 0 ≤ (((d+3:ℕ):ℝ)*Sa)^m := by positivity
  gcongr

theorem retGK_nonneg (i : ℕ) {a σ δ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) : 0 ≤ retGK i a σ δ := by
  unfold retGK
  have : 0 ≤ (max σ ((a^2*σ)^3))^(2*i+4-1) := pow_nonneg (le_max_of_le_left hσ) _
  positivity

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The descent errors of the slab weight, uniformly in the time.** -/
theorem desc_slab_unif (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (i l : ℕ)
    {τmax C B T Zs Zd Cd C0 Ut R Cl κ μ T2 Tst δ Zs1 : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc (i+1)) (hc : 0<C) (hT : 0 ≤ T) (hTB : T ≤ n*B)
    (hU : 0 ≤ Ut) (hR : 0<R)
    (hTst : n*B+(l:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    {Ss Sl : Matrix J J ℝ} {σ μs κR κS : ℝ} (hσ : 0 ≤ σ) (hSs : ‖Ss‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS)
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*B),‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 B,∀ r ∈ Set.Icc u B,
      ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤ (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 B,‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤ Cd)
    (Xb Kr Aa : ℕ → ℝ) (hXb : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ Xb l' ∧
      ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ u*Kr l') (hKr : ∀ l',0 ≤ Kr l')
    (hA : ∀ l',0 ≤ Aa l') (hT2 : n*B+(l:ℝ)*(H+τmax) ≤ T2)
    (hTw : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 B,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u) T2 (Aa l'))
    (hδ : ‖Ss-Sl‖ ≤ δ) (hZ1 : ∀ u ∈ Set.Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l u‖ ≤ Zs1)
    {r : ℝ} (hr : r ∈ Set.Icc 0 B) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ t in (0)..T,retG Ss (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      (newErrS n i b0 (sc (i+1)) B T Zs Zd Cd C0 g0 σ+
      abs b0*(wS σ (κR*κS*κR) μs (2*i+3)*(oldB ν n (2*i+3) C R Ut Cl κ μ 0 (Aa l) B+
        ((((2*i+3+3).factorial:ℝ)/((2*i+3+1).factorial:ℝ))*(((2*i+3:ℕ):ℝ)+1)^2)*
        (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(13*(Xb l*delay193 Ut+Ut/n*Kr l))))))+
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS σ (κR*κS*κR) μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (Xb (l-(m+1))) (n*B) (Aa (l-(m+1))) B)+
      |b0| *(T^2/n)*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*C0)))*Kr l)+
      |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
        ((2*i+3+3:ℕ)*δ*σ^(2*i+3+3-1)*Zs1))+
      |b0| *(T*retGK i ‖(U)⁻¹‖ σ δ)*Xb l := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨hr0,hrB⟩ := hr
  have hnr : n*r ≤ n*B := mul_le_mul_of_nonneg_left hrB hn'.le
  set X : ℕ → ℝ := fun l' => min (Xb l') (r*Kr l')
  have hX : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ X l' := fun l' hl u hu => by
    have h := hXb l' hl u ⟨hu.1,hu.2.trans hrB⟩
    exact le_min h.1 (h.2.trans (mul_le_mul_of_nonneg_right hu.2 (hKr l')))
  have hX0 : ∀ l' ≤ l,0 ≤ X l' := fun l' hl => (norm_nonneg _).trans (hX l' hl 0 ⟨le_rfl,hr0⟩)
  have hd := desc_slab_S hν hε hs hn dd b0 H sc a τ z hχ S0 hS i l (r:=r) (B:=B) (T:=T) (Ut:=Ut) hH hτmax hτ hτ' hb0
    hsc hc hr0 hrB hT hU hR
    (by have := mul_nonneg (Nat.cast_nonneg l) (add_nonneg hH hτmax); linarith) decay hCl hμ hκ hloc hσ hSs hSl hμs
    hκR hκS hΨ hΦ hSL g0 hg0c (fun t ht => hg0 t ⟨ht.1,ht.2.trans hnr⟩) hC0
    (fun u hu => hZs u ⟨hu.1,hu.2.trans hrB⟩) (fun u hu => hZd u ⟨hu.1,hu.2.trans hrB⟩ r ⟨hu.2,hrB⟩) hZd0
    (fun u hu => hCd u ⟨hu.1,hu.2.trans hrB⟩) X Aa hX hA
    (by have := mul_nonneg (Nat.cast_nonneg l) (add_nonneg hH hτmax); linarith)
    (fun l' hl u hu => hTw l' hl u ⟨hu.1,hu.2.trans hrB⟩)
  refine hd.trans ?_
  have hZs0 : 0 ≤ Zs := (norm_nonneg _).trans (hZs 0 ⟨le_rfl,hr0.trans hrB⟩)
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨le_rfl,hr0.trans hrB⟩)
  have hg00 : ∀ t,0 ≤ t → t ≤ n*B → 0 ≤ g0 t := fun t h0 h1 => (norm_nonneg _).trans (hg0 t ⟨h0,h1⟩)
  -- the new-leg error
  have e1 : newErrS n i b0 (sc (i+1)) r (min T (n*r)) Zs Zd Cd C0 g0 σ ≤ newErrS n i b0 (sc (i+1)) B T Zs Zd Cd C0 g0 σ :=
    newErrS_unif n i g0 hg0c (fun t ht => hg00 t ht.1 ht.2) hn hsc hr0 hrB hT hTB hZs0 hZd0 hCd0
      ((hg00 0 le_rfl (mul_nonneg hn'.le (hr0.trans hrB))).trans (hC0 0 ⟨le_rfl,hT⟩)) hσ
  have hw1 : 0 ≤ 2*(κR*κS*κR)*(2*(1+1/μs))^3 := by have := one_div_nonneg.2 hμs.le; positivity
  have hwS : 0 ≤ wS σ (κR*κS*κR) μs (2*i+3) := by
    unfold wS; exact mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _) (pow_nonneg hw1 _)
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (oldB_unif ν n (2*i+3) (R:=R) (B:=B) hc hn hU hr0 hCl hκ hμ
    (hX0 l le_rfl) (min_le_left _ _) (hKr l) (fun _ => min_le_right _ _) (mul_nonneg (hA l) (brk_nonneg n le_rfl))) hwS)
    (abs_nonneg b0)
  have e3 : ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS σ (κR*κS*κR) μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (X (l-(m+1))) (n*r) (Aa (l-(m+1))) B) ≤
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS σ (κR*κS*κR) μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (Xb (l-(m+1))) (n*B) (Aa (l-(m+1))) B) :=
    sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (insB_mono ν n (2*i+3) (m+1) (sum_nonneg fun _ _ => abs_nonneg _) hc (div_nonneg hb00 hn'.le)
        (hX0 _ (Nat.sub_le _ _)) (min_le_left _ _) (mul_nonneg hn'.le hr0) hnr) hwS)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have e4 := window_head_le hν hε hs i (b0:=b0) hσ hSl hT hr0 hn
    (fun t ht => (hg0 t ⟨ht.1,ht.2.trans hTB⟩).trans (hC0 t ht)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r) (hKr l)
    (hXb l le_rfl r ⟨hr0,hrB⟩).2
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hrc : 0 ≤ raiseCost ν (2*i+3) := Real.sqrt_nonneg _
  have e5 : |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
        ((2*i+3+3:ℕ)*‖Ss-Sl‖*σ^(2*i+3+3-1)*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r‖)) ≤
      |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
        ((2*i+3+3:ℕ)*δ*σ^(2*i+3+3-1)*Zs1)) := by
    have := hZ1 r ⟨hr0,hrB⟩
    gcongr
  have e6 : |b0| *(T*retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖)*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      |b0| *(T*retGK i ‖(U)⁻¹‖ σ δ)*Xb l :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (retGK_mono i (norm_nonneg _) hσ hδ) hT) (abs_nonneg _)) (hXb l le_rfl r ⟨hr0,hrB⟩).1 (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hT (retGK_nonneg i (norm_nonneg _) hσ hδ0)))
  linarith

end
end SlabHeat3D
