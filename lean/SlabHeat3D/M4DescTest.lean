import SlabHeat3D.M4DescUnif
import SlabHeat3D.M4TwoInd
import SlabHeat3D.M4RecSmall
import SlabHeat3D.M4RecInputs
import SlabHeat3D.M4KerTail
import SlabHeat3D.M4RecF0
import SlabHeat3D.M4RecLevelM

/-!
# M4: the descent error of the test recursion on one slab

`desc_slab_unif` with the sizes of the test recursion (source `S_0=nε\mathsf R_2G`) supplied:
the norm bound `coarseB` (`rec_slab_coarse`), its time derivative (`rec_slab_Zd`), the generator
bound `recF/\sqrt n` (`rec_slab_Cd`), the linear start (`rec_small_r`), and the two-leg readings
`twoA` (`rec_twoRd_face`), with the return windows `T=U_t=U_*` and the kernel bound `kerG`.
The result is the explicit error `descTestB`, uniform in `r\in[0,B]`, for all `i<m`, `l\le P`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The uniform descent error of the test recursion. -/
def descTestB (ν : ℝ) (n i l : ℕ) (ε b0 B C p Xχ Xχ' S0n Gn Sa σ Cs μs R Cl κ μ Lk mc a0 ai δ Kr0 : ℝ)
    (sc : ℕ → ℝ) : ℝ :=
  let X := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn)
  let X' := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' Gn)
  let Aa := fun l' => twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*Gn)*13))) ε b0 B Sa (n*B)
    (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)) (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C) X i l'
  let Kr := fun l' : ℕ => 2^(i+l')*Kr0^i*(b0*p*B)^l'*(Xχ*S0n)
  let T := Ustar n
  let C0 := Lk*mc*(a0^4*σ^2)
  (newErrS n i b0 (sc (i+1)) B T (X i l) (X' i l) (recF n ν ε X X' sc b0 p Xχ S0n i l/Real.sqrt n) C0
    (kerG Lk mc a0 σ) σ+
  abs b0*(wS σ Cs μs (2*i+3)*(oldB ν n (2*i+3) C R T Cl κ μ 0 (Aa l) B+
    ((((2*i+3+3).factorial:ℝ)/((2*i+3+1).factorial:ℝ))*(((2*i+3:ℕ):ℝ)+1)^2)*
    (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(13*(X i l*delay193 T+T/n*Kr l))))))+
  ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
    (wS σ Cs μs (2*i+3)*insB ν n (2*i+3) (m+1) Sa C (b0/n) (X i (l-(m+1))) (n*B) (Aa (l-(m+1))) B)+
  |b0| *(T^2/n)*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*C0)))*Kr l)+
  |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
    ((2*i+3+3:ℕ)*δ*σ^(2*i+3+3-1)*X (i+1) l))+
  |b0| *(T*retGK i ai σ δ)*X i l

/-- `twoA` at `(i,l)` reads `X` only at the levels `\le i`. -/
theorem twoA_congr (A00 ε b0 B Sa nB K c1 : ℝ) {X Y : ℕ → ℕ → ℝ} :
    ∀ i,(∀ i' ≤ i,∀ l,X i' l=Y i' l) → ∀ l,twoA A00 ε b0 B Sa nB K c1 X i l=twoA A00 ε b0 B Sa nB K c1 Y i l := by
  intro i; induction i with
  | zero =>
    intro _ l; induction l with
    | zero => simp [twoA]
    | succ l ih => simp only [twoA]; rw [ih]
  | succ i ihi =>
    intro h l
    have h' : ∀ i' ≤ i,∀ l,X i' l=Y i' l := fun i' hi' => h i' (by omega)
    induction l with
    | zero => simp only [twoA]; rw [ihi h' 0,h i (by omega) 0]
    | succ l ihl => simp only [twoA]; rw [ihi h' (l+1),h i (by omega) (l+1),ihl]

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

include hν hε hs in
set_option maxHeartbeats 4000000 in
/-- **The descent error of the test recursion, uniformly in the time.** -/
theorem desc_test_pt (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {C B p Xχ Xχ' Tst R Cl κ μ σ μs κR κS δ Lk mc a0 Kr0 : ℝ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc : 0<C) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ')
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hR : 0<R) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    {Ss Sl : Matrix J J ℝ} (hσ : 0 ≤ σ) (hSs : ‖Ss‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS)
    (hLk : 0 ≤ Lk) (hmc : 0 ≤ mc)
    (hg0 : ∀ t ∈ Icc 0 (n*B),‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤
      kerG Lk mc a0 σ t)
    (hδ : ‖Ss-Sl‖ ≤ δ) (hKr0 : 0 ≤ Kr0) (hKr : ∀ i' ≤ m,riseK n ν ε C B i' ≤ Kr0) :
    ∀ i < m,∀ l ≤ P,∀ r ∈ Icc 0 B,
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss)
        (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) (i+1) l r))+
      b0 • (∫ t in (0)..Ustar n,retG Ss (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i l r)‖ ≤
      descTestB ν n i l ε b0 B C p Xχ Xχ' ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ ‖G‖ (∑ ν',|a ν'|) σ (κR*κS*κR) μs R Cl κ μ
        Lk mc a0 ‖(U)⁻¹‖ δ Kr0 sc := by
  intro i hi l hl r hr
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hS : ∀ q,permL q S0=S0 := fun q => by
    simp only [S0,ContinuousLinearMap.smul_apply,map_smul,permL_rise]
  have hnB : 0 ≤ (n:ℝ)*B := by positivity
  have hmP : (0:ℝ) ≤ (m:ℝ)+2*P := by positivity
  have hTst0 : (n:ℝ)*B ≤ Tst := by nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hTst0⟩
  have hτ : ∀ ν',0 ≤ H+τ ν' := fun ν' => by linarith [(abs_le.1 (hτH ν')).1]
  have hτ' : ∀ ν',τ ν' ≤ H := fun ν' => (le_abs_self _).trans (hτH ν')
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  have hXχ' : 0 ≤ Xχ' := (abs_nonneg _).trans (hX' 0 ⟨le_rfl,hB⟩)
  have hx0 : 0 ≤ x00 n ν ε C B Xχ ‖G‖ := by unfold x00; positivity
  have hx0' : 0 ≤ x00 n ν ε C B Xχ' ‖G‖ := by unfold x00; positivity
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hsc 0) hc hB hX decayB
  have h00' := rec00_rise hν hε hs hn b0 H sc a τ z hχ' G (hsc 0) hc hB hX' decayB
  set X := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖) with hXd
  set X' := coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖) with hX'd
  have hXb := rec_slab_coarse0_le hν hε hs m hn b0 H sc a τ z hχc S0 hsc hc hB (by rw [hb0]; positivity) hp hX hP decayB
    hx0 h00
  have hCd := rec_slab_Cd0_le hν hε hs m hn b0 H sc a τ z hχd hχ' hχ0 S0 hsc hc hB (by rw [hb0]; positivity) hp hX hX' hP
    decayB hx0 h00 hx0' h00' i hi.le l
  have hex : ∀ i' l',∃ K,∀ u ∈ Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u‖ ≤ K := fun i' l' => by
    have hcn : Continuous fun u => ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u‖ :=
      (rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχc i' l').norm
    obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B)).exists_bound_of_continuousOn hcn.continuousOn
    exact ⟨K,fun u hu => by simpa using hK u hu⟩
  set Xt : ℕ → ℕ → ℝ := fun i' l' => if i' ≤ m then X i' l' else Classical.choose (hex i' l') with hXtd
  have hTw0 := rec_twoRd_face hν hε hs hn dd b0 H sc a τ z hχc G hG hc hB hH hH hτ hτ' hsc decay hX Xt
    (fun i' l' u hu => by
      simp only [Xt]; split_ifs with h
      · exact hXb i' h l' u hu
      · exact Classical.choose_spec (hex i' l') u hu)
  have hTw : ∀ l',∀ u ∈ Icc 0 B,_ := fun l' u hu => by
    have := hTw0 i l' u hu
    rwa [twoA_congr _ _ _ _ _ _ _ _ i (X:=Xt) (Y:=X) (fun i' hi' l'' => if_pos (hi'.trans hi.le)) l'] at this
  set Aa := fun l' => twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*‖G‖)*13))) ε b0 B
    (∑ ν',|a ν'|) (n*B) (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))
    (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C) X i l' with hAad
  set Kr := fun l' : ℕ => 2^(i+l')*Kr0^i*(b0*p*B)^l'*(Xχ*‖S0‖) with hKrd
  set T2 := Tst-((i:ℝ)+l+1)*(n*B+H+H) with hT2d
  have hil : (i:ℝ)+2*l+2 ≤ (m:ℝ)+2*P+3 := by
    have : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    have : (l:ℝ) ≤ P := by exact_mod_cast hl
    linarith
  have hT2 : n*B+(l:ℝ)*(H+H) ≤ T2 := by
    have h1 : ((i:ℝ)+2*l+2)*(n*B+2*H) ≤ Tst :=
      (mul_le_mul_of_nonneg_right hil (by positivity)).trans hTst
    simp only [T2]; nlinarith
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hq0 : 0 ≤ b0*p*B := mul_nonneg (mul_nonneg hb00 hp) hB
  have hX0 : ∀ i l,0 ≤ X i l := coarseB_nonneg (fun i => riseK_nonneg n ν ε C B i) hq0 hx0
  have hX'0 : ∀ i l,0 ≤ X' i l := coarseB_nonneg (fun i => riseK_nonneg n ν ε C B i) hq0 hx0'
  have hTl : ∀ l' ≤ l,T2 ≤ Tst-((i:ℝ)+l'+1)*(n*B+H+H) := fun l' hl' => by
    have h1 : (l':ℝ) ≤ l := by exact_mod_cast hl'
    have h2 : ((i:ℝ)+l'+1)*(n*B+H+H) ≤ ((i:ℝ)+l+1)*(n*B+H+H) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp only [T2]; linarith
  have hmC : 0 ≤ EulerSum.mixedCost44 ν C := (EulerSum.mixed_cost_pos hc).le
  have hA : ∀ l',0 ≤ Aa l' := fun l' => twoA_nonneg b0 (n*B) _
    (mul_nonneg hε (by have := mul_nonneg hXχ (norm_nonneg G); positivity)) hε hB
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity) hX0 i l'
  have hTst1 : n*B+(l:ℝ)*(H+H) ≤ Tst := by
    have : 0 ≤ ((i:ℝ)+l+1)*(n*B+H+H) := by positivity
    linarith
  have hd := desc_slab_unif hν hε hs hn dd b0 H sc a τ z hχc S0 hS i l (τmax:=H) (T:=Ustar n) (Ut:=Ustar n) (R:=R)
    (Tst:=Tst) (T2:=T2) (δ:=δ) (Zs1:=X (i+1) l)
    hH hH hτ hτ' hb0 (hsc (i+1)) hc (Ustar_nonneg n) hUB (Ustar_nonneg n) hR hTst1 decay hCl hμ hκ hloc hσ hSs hSl hμs
    hκR hκS hΨ hΦ hSL (kerG Lk mc a0 σ) (kerG_cont _ _ _ _) hg0 (fun t _ => kerG_le hLk hmc t)
    (fun u hu => hXb i hi.le l u hu)
    (fun u hu r' hr' => rec_slab_Zd0_le hν hε hs m hn b0 H sc a τ z hχd hχ' hχ0 S0 hsc hc hB hb00 hp hX' hP decayB hx0' h00' i hi.le l
      (r:=r') ⟨hu.1.trans hr'.1,hr'.2⟩ u ⟨hu.1,hr'.1⟩) (hX'0 i l) (fun u hu => hCd u hu)
    (fun l' => X i l') Kr Aa
    (fun l' _ u hu => ⟨hXb i hi.le l' u hu,rec_small_r_le hν hε hs m hn b0 H sc a τ z hχc S0 hsc hc hB hb00 hp hX hKr0 hP decayB
      i l' hi.le (fun i' hi' => hKr i' (by omega)) hu⟩) (fun l' => by simp only [Kr]; positivity) hA hT2
    (fun l' hl' u hu => twoRd_mono hν hε hs (hTl l' hl') le_rfl (hTw l' u hu))
    hδ (fun u hu => hXb (i+1) hi l u hu) hr
  exact hd

end
end SlabHeat3D
