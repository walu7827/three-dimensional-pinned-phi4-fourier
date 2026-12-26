import SlabHeat3D.M4DescSeq
import SlabHeat3D.M4QReadSize
import SlabHeat3D.M4GramPair
import SlabHeat3D.M4EnergyDesc

/-!
# M4: the cut readings of the summed test levels along the sequence

growing.tex, proof of le:gr-identities: "Below `U_*`, a term with `l'≥1` insertions in the current
interval gains `U_*/n`". The readings `read193` of the summed level `Z_i=\sum_{l\le P_*}Z_{i,l}`
are the input `β` of `diag_qB` (and of `allPairs_read`). Per window the reading is
`A_{i,l}brk(n,U_*)+physRowConst·(U_*/n)·S_{i,l}` (`rec_read193_size` with the read time
`T=\min(r,U_*/n)`; for `r<U_*/n` the reading starts at `Z(0)=0`). Summed over `l\le P_*` and
along the test sequence this is negligible (`zread_seq`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

theorem srcB_congr (n : ℕ) (ν ε b0 p Xχ S0n : ℝ) {X Y : ℕ → ℕ → ℝ} (i l : ℕ)
    (h : ∀ i' ≤ i,∀ l',X i' l'=Y i' l') : srcB n ν ε b0 p Xχ S0n X i l=srcB n ν ε b0 p Xχ S0n Y i l := by
  unfold srcB
  rw [h i le_rfl (l-1),h (i-1) (Nat.sub_le _ _) l]

theorem srcB_nonneg (n : ℕ) (ν ε b0 p Xχ S0n : ℝ) {X : ℕ → ℕ → ℝ} (hX : ∀ i l,0 ≤ X i l) (hp : 0 ≤ p)
    (hXS : 0 ≤ Xχ*S0n) (i l : ℕ) : 0 ≤ srcB n ν ε b0 p Xχ S0n X i l := by
  have rc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  unfold srcB
  have h1 : 0 ≤ (if i=0 then (if l=0 then Xχ*S0n else 0) else
      |(n:ℝ)*ε| *(raiseCost ν (2*(i-1)+3)*X (i-1) l)) := by
    split_ifs
    · exact hXS
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (mul_nonneg (rc _) (hX _ _))
  have h2 : 0 ≤ (if l=0 then 0 else |b0| *(p*X i (l-1))) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (mul_nonneg hp (hX _ _))
  linarith

theorem srcB_mono_S0 (n : ℕ) (ν ε b0 p Xχ : ℝ) {S0n S0n' : ℝ} (X : ℕ → ℕ → ℝ) (hXχ : 0 ≤ Xχ)
    (h : S0n ≤ S0n') (i l : ℕ) : srcB n ν ε b0 p Xχ S0n X i l ≤ srcB n ν ε b0 p Xχ S0n' X i l := by
  unfold srcB
  have : Xχ*S0n ≤ Xχ*S0n' := mul_le_mul_of_nonneg_left h hXχ
  split_ifs <;> linarith

include hν hε hs in
/-- `recSrc_le` with the insertion bound only at the degree of the level. -/
theorem recSrc_le' (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → (ℤ × ℤ))
    (χ : ℝ → ℝ) (S0 : Ten (SlabCoord (Site n M)) 4) {p Xχ : ℝ} (hp : 0 ≤ p) (X : ℕ → ℕ → ℝ) (u : ℝ)
    (i l : ℕ) (hP : ∀ v : Ten (SlabCoord (Site n M)) (2*i+4),‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖) (hχ : |χ u| ≤ Xχ)
    (hX : ∀ i l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l) :
    ‖recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l u‖ ≤ srcB n ν ε b0 p Xχ ‖S0‖ X i l := by
  have rc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  have rise : ∀ i' l',‖(((n:ℝ)*ε) • riseL U⁻¹ (2*i'+3)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l' u)‖ ≤
      |(n:ℝ)*ε| *(raiseCost ν (2*i'+3)*X i' l') := fun i' l' => by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((riseL_le hν hε hs _ _).trans
      (mul_le_mul_of_nonneg_left (hX i' l') (rc _))) (abs_nonneg _)
  rcases i with _|i <;> rcases l with _|l
  · simp only [recSrc,srcB,if_true]
    rw [norm_smul,Real.norm_eq_abs,add_zero]
    exact mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
  · simp only [recSrc,srcB,if_true,Nat.add_one_ne_zero,if_false,zero_add,Nat.add_sub_cancel]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left (hX 0 l) hp)) (abs_nonneg _)
  · simp only [recSrc,srcB,if_true,Nat.add_one_ne_zero,if_false,add_zero,Nat.add_sub_cancel]
    exact rise i 0
  · simp only [recSrc,srcB,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    refine (norm_add_le _ _).trans (add_le_add (rise i (l+1)) ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left (hX (i+1) l) hp)) (abs_nonneg _)

include hν hε hs in
/-- `rec_read193_size` with the insertion bound only at the degree of the level. -/
theorem rec_read193_size' (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → (ℤ × ℤ)) {χ : ℝ → ℝ} (hχc : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    (hS : ∀ p,permL p S0=S0) (i l : ℕ) (hsc : 0 ≤ sc i) {p Xχ : ℝ} (hp : 0 ≤ p) (X : ℕ → ℕ → ℝ)
    {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (hP : ∀ v : Ten (SlabCoord (Site n M)) (2*i+4),‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hχ : ∀ u ∈ Icc (r-T) r,|χ u| ≤ Xχ)
    (hX : ∀ u ∈ Icc (r-T) r,∀ i l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l)
    (htw : TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l (r-T)) Th A)
    {d' : ℕ} (e : MarkLayout (2*i+3+1) d') (u v : Equiv.Perm I) (ic c : Bool) :
    cLength (EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r)).val) ≤
      A*brk n (n*T)+physRowConst ν*(T*srcB n ν ε b0 p Xχ ‖S0‖ X i l) := by
  refine (rec_read193 hν hε hs hn b0 H sc a τ z hχc S0 hS i l hsc hT hTh htw e u v ic c).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (physRowConst_nonneg ν)))
  have hle : r-T ≤ r := by linarith
  have := intervalIntegral.integral_mono_on hle
    ((recSrc_cont hν hε hs b0 H sc a τ z χ S0 hχc i l).norm.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    (continuous_const.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
    (fun u hu => recSrc_le' hν hε hs b0 H sc a τ z χ S0 hp X u i l hP (hχ u hu) (hX u hu))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at this
  exact this

include hν hε hs in
theorem slabSum_symm (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχc : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (P i : ℕ) (r : ℝ)
    (q : Equiv.Perm (Fin (2*i+4))) :
    permL q (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)=slabSum hν hε hs b0 H sc a τ z χ S0 P i r := by
  unfold slabSum; rw [map_sum]
  exact sum_congr rfl fun l _ => rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r q

/-- The cut reading is linear in the symmetric tensor. -/
theorem read193_symOf_sum {d d' : ℕ} {κ : Type*} (S : Finset κ) (Zs : κ → Ten J (d+1))
    (hZ : ∀ l p,permL p (Zs l)=Zs l) (hsum : ∀ p,permL p (∑ l ∈ S,Zs l)=∑ l ∈ S,Zs l)
    (σ : Fin 2 → Equiv.Perm I) (B : Matrix I I ℝ) (e : MarkLayout (d+1) d') (c : Fin 2 → Bool) :
    EulerSum.read193 σ B 0 e c (symOf (∑ l ∈ S,Zs l) hsum).val=
      fun x => ∑ l ∈ S,EulerSum.read193 σ B 0 e c (symOf (Zs l) (hZ l)).val x := by
  funext x
  simp only [EulerSum.read193,symOf,symC,cSlots,WithLp.ofLp_sum,Finset.sum_apply,Complex.ofReal_sum,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- The reading bound of one window: two-leg part after `U_*`, source part times `U_*/n`. -/
def readTB (ν : ℝ) (n i l : ℕ) (ε b0 B C p Xχ Gn Sa S0n : ℝ) : ℝ :=
  twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*Gn)*13))) ε b0 B Sa (n*B)
    (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)) (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C)
    (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn)) i l*brk n (Ustar n)+
  physRowConst ν*(Ustar n/n*srcB n ν ε b0 p Xχ S0n (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ Gn)) i l)

include hν hε hs in
set_option maxHeartbeats 4000000 in
/-- **The cut readings of the summed level on one slab.** -/
theorem zread_slab (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχc : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {C B p Xχ Tst : ℝ} (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc : 0<C)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u,|χ u| ≤ Xχ) (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hS : ∀ q,permL q ((((n:ℝ)*ε) • riseL U⁻¹ 1) G)=(((n:ℝ)*ε) • riseL U⁻¹ 1) G)
    {R : ℝ} (hR : ∀ i ≤ m,∀ l ≤ P,readTB ν n i l ε b0 B C p Xχ ‖G‖ (∑ ν',|a ν'|) ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ ≤ R) :
    ∀ i ≤ m,∀ r ∈ Icc 0 B,∀ {d' : ℕ} (e : MarkLayout (2*i+3+1) d') (u v : Equiv.Perm I) (ic c : Bool),
    cLength (EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)
        (slabSum_symm hν hε hs b0 H sc a τ z hχc _ hS P i r)).val) ≤ ((P:ℝ)+1)*R := by
  intro i hi r hr d' e u v ic c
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
  -- one window
  have hwin : ∀ l ≤ P,cLength (EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r)).val) ≤ R := by
    intro l hl
    refine le_trans ?_ (hR i hi l hl)
    have hsB : srcB n ν ε b0 p Xχ ‖S0‖ Xt i l=srcB n ν ε b0 p Xχ ‖S0‖ X i l := srcB_congr _ _ _ _ _ _ _ i l hcg
    have hsB0 : 0 ≤ srcB n ν ε b0 p Xχ ‖S0‖ X i l :=
      srcB_nonneg _ _ _ _ _ _ _ hX0 hp (mul_nonneg hXχ (norm_nonneg _)) i l
    have hc1 : 0 ≤ √(physRowConst ν^3)*EulerSum.mixedCost44 ν C :=
      mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos hc).le
    have hA0 : 0 ≤ twoA (ε*(2*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Xχ*‖G‖)*13))) ε b0 B (∑ ν',|a ν'|) (n*B)
        (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)) (√(physRowConst ν^3)*EulerSum.mixedCost44 ν C)
        X i l := twoA_nonneg _ _ _ (by positivity) hε hB (sum_nonneg fun _ _ => abs_nonneg _) hc1 hX0 i l
    have hbrk := brk_nonneg n (Ustar_nonneg n)
    have hpr := physRowConst_nonneg ν
    have hl' : (l:ℝ) ≤ P := by exact_mod_cast hl
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    have hH2 : 0 ≤ (n:ℝ)*B+H+H := by linarith
    have hTh : Ustar n ≤ Tst-((i:ℝ)+l+1)*(n*B+H+H) := by nlinarith
    have hT0 : 0 ≤ Ustar n/n := div_nonneg (Ustar_nonneg n) hnr.le
    unfold readTB
    by_cases hrT : Ustar n/n ≤ r
    · have htw := hTw0 i l (r-Ustar n/n) ⟨by linarith,by linarith [hr.2]⟩
      rw [twoA_congr _ _ _ _ _ _ _ _ i (X:=Xt) (Y:=X) hcg l] at htw
      have h := rec_read193_size' hν hε hs hn b0 H sc a τ z hχc S0 hS i l (hsc i) hp Xt (r:=r) hT0
        (by rw [mul_div_cancel₀ _ hnr.ne']; exact hTh) (hP i hi) (fun u _ => hX u)
        (fun u hu => hXt u ⟨by linarith [hu.1],hu.2.trans hr.2⟩) htw e u v ic c
      rw [mul_div_cancel₀ _ hnr.ne',hsB] at h
      exact h
    · push Not at hrT
      have htw : TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l (r-r)) (n*r) 0 := by
        rw [sub_self,rec_slab_zero]; exact twoRd_zero hν hε hs _
      have h := rec_read193_size' hν hε hs hn b0 H sc a τ z hχc S0 hS i l (hsc i) hp Xt (r:=r) hr.1
        le_rfl (hP i hi) (fun u _ => hX u)
        (fun u hu => hXt u ⟨by linarith [hu.1],hu.2.trans hr.2⟩) htw e u v ic c
      rw [hsB,zero_mul,zero_add] at h
      refine h.trans ?_
      have : r*srcB n ν ε b0 p Xχ ‖S0‖ X i l ≤ Ustar n/n*srcB n ν ε b0 p Xχ ‖S0‖ X i l :=
        mul_le_mul_of_nonneg_right hrT.le hsB0
      nlinarith [mul_nonneg hA0 hbrk]
  -- sum over the windows
  have hsum := read193_symOf_sum (range (P+1)) (fun l => recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
    (fun l q => rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r q)
    (slabSum_symm hν hε hs b0 H sc a τ z hχc S0 hS P i r) ![u,v] U e ![ic,c]
  have h := coeff_sum (range (P+1)) (fun l => EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχc S0 hS i l r)).val) R
    (fun l hl => hwin l (Nat.lt_succ_iff.1 (mem_range.1 hl)))
  rw [card_range] at h
  push_cast at h
  unfold slabSum
  rw [hsum]
  exact h

end slab
section seq
variable {nS : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The window reading bounds are negligible** on `i\le m`, `l\le P`. -/
theorem negl_readTest (hn : Tendsto nS atTop atTop) (ν : ℝ) {C1 C2 ℓ1 : ℝ}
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
    Negl nS (fun j => ((range (mS j+1)) ×ˢ (range (PS j+1))).sup' ⟨(0,0),by simp⟩
      (fun il => readTB ν (nS j) il.1 il.2 (εS j) ((nS j:ℝ)*εS j^2) (BS j) (CS j) (pS j) (XχS j) (GS j)
        (SaS j) (S0S j))) := by
  refine negl_sup _ _ _ fun σ' hσ' => ?_
  set iS : ℕ → ℕ := fun j => (σ' j).1 with hiSd
  set lS : ℕ → ℕ := fun j => (σ' j).2 with hlSd
  have hiS : ∀ j,iS j ≤ mS j := fun j => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (hσ' j)).1)
  have hlS : ∀ j,lS j ≤ PS j := fun j => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (hσ' j)).2)
  have hl8 : ∀ j,(lS j:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 := fun j =>
    (Nat.cast_le.2 ((hlS j).trans (hP j))).trans (Pstar_le' _)
  have hmS : Coarse nS (fun j => (mS j:ℝ)) :=
    ((Coarse.const hn C2).mul hn ((Coarse.const hn 1).add hn (coarse_k hn))).mono (by
      filter_upwards [hmk] with j h
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)]
      exact h)
  have hiC : ∀ᶠ j in atTop,(iS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := by
    filter_upwards [hmk] with j h
    exact (Nat.cast_le.2 (hiS j)).trans h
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
  set AS : ℕ → ℝ := fun j => (3*GGr j)^(iS j)*(3*GG j)^(lS j)*(A00 j+Sb j) with hASd
  set Kt : ℕ → ℝ := fun j => 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (CS j)) with hKtd
  set Aa : ℕ → ℝ := fun j => twoA (A00 j) (εS j) (b0S j) (BS j) (SaS j) (nS j*BS j) (Kt j) (c1 j) (X j)
    (iS j) (lS j) with hAad
  have hA000 : ∀ j,0 ≤ A00 j := fun j => by
    have := hε0 j; have := hc10 j; have := hXχ0 j; have := hG0 j; simp only [A00]; positivity
  have hSb0 : ∀ j,0 ≤ Sb j := fun j => by
    have := hε0 j; have := hc10 j; have := hXS0 j; simp only [Sb]; positivity
  have hGG1 : ∀ j,1 ≤ GG j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  have hGGr1 : ∀ j,1 ≤ GGr j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  have hAS0 : ∀ j,0 ≤ AS j := fun j => by
    have := hGG1 j; have := hGGr1 j; have := hA000 j; have := hSb0 j; simp only [AS]; positivity
  have hAa0 : ∀ j,0 ≤ Aa j := fun j => twoA_nonneg _ _ _ (hA000 j) (hε0 j) (hB0 j) (hSa0 j) (hc10 j)
    (hX0 j) (iS j) (lS j)
  have hAale : ∀ᶠ j in atTop,Aa j ≤ AS j := by
    filter_upwards [hG1,hG2,hXle] with j g1 g2 xl
    exact twoA_le (iS j) (lS j) (hA000 j) (hε0 j) (hB0 j) (hSa0 j) (hc10 j) (hX0 j) (hGGr1 j) (hGG1 j) (hSb0 j)
      (fun i' hi' => g1 i' (lt_of_lt_of_le hi' (hiS j))) (fun i' hi' => g2 i' (hi'.trans (hiS j)))
      (fun i' l'' hi' hl'' => by
        have x := xl i' l'' (by have := hiS j; omega) ((Nat.cast_le.2 hl'').trans (hl8 j))
        have hc : (((2*i'+3:ℕ):ℝ)+1) ≤ (((2*mS j+3:ℕ):ℝ)+1) := by
          have : (i':ℝ) ≤ mS j := by have := hiS j; exact_mod_cast (by omega : i' ≤ mS j)
          push_cast; linarith
        have := hε0 j; have := hc10 j; have := hX0 j i' l''
        simp only [Sb]
        gcongr) (iS j) (lS j) le_rfl le_rfl
  -- the two-leg bound is `ε` times a coarse factor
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
  have hAneg : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)) := by
    refine ((negl_rpow (nS:=nS) ((1:ℝ)/20) (by norm_num)).mul_coarse hn
      (((Coarse.const hn (Real.sqrt ℓ1)).mul hn hEE1).mul hn hWc)).mono ?_
    filter_upwards [hiC,npos_eventually hn] with j hi hn1
    have n1 : 0 < nS j := by exact_mod_cast (show (0:ℝ) < nS j by linarith)
    have p3 := pow3_exp_le2 (nS j) (iS j) (lS j) hC1 hC2 (le_trans zero_le_one (hGGr1 j))
      (le_trans zero_le_one (hGG1 j)) le_rfl le_rfl hi (hl8 j)
    have ee := eps_rpow_le n1 (hε0 j) (hnε j)
    have e : A00 j+Sb j = εS j*W j := by simp only [A00,Sb,W]; ring
    have r0 : 0 ≤ (nS j:ℝ)^((9:ℝ)/20) := by positivity
    rw [abs_of_nonneg (mul_nonneg (hAS0 j) r0),abs_of_nonneg (by have := hW0 j; positivity)]
    simp only [AS]
    rw [e]
    calc (3*GGr j)^(iS j)*(3*GG j)^(lS j)*(εS j*W j)*(nS j:ℝ)^((9:ℝ)/20)
        = (3*GGr j)^(iS j)*(3*GG j)^(lS j)*W j*(εS j*(nS j:ℝ)^((9:ℝ)/20)) := by ring
      _ ≤ Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j*(Real.sqrt ℓ1*(nS j:ℝ)^(-((1:ℝ)/20))) := by
          have := hε0 j; have := hW0 j
          exact mul_le_mul (mul_le_mul_of_nonneg_right p3 (hW0 j)) ee (by positivity)
            (mul_nonneg (Real.exp_pos _).le (hW0 j))
      _ = (nS j:ℝ)^(-((1:ℝ)/20))*(Real.sqrt ℓ1*Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j) := by ring
  -- the two-leg part
  have hpart1 : Negl nS (fun j => Aa j*brk (nS j) (Ustar (nS j))) := by
    refine (hAneg.mul_coarse hn (Coarse.const hn 2)).mono ?_
    filter_upwards [hAale,npos_eventually hn] with j ha hn1
    have hb := brk_Ustar_le hn1
    have hb0' := brk_nonneg (nS j) (Ustar_nonneg (nS j))
    have h1 : (nS j:ℝ)^(-((1:ℝ)/200000)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h2 : 1 ≤ (nS j:ℝ)^((9:ℝ)/20) := Real.one_le_rpow hn1 (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (hAa0 j) hb0'),abs_of_nonneg (by have := hAS0 j; positivity)]
    calc Aa j*brk (nS j) (Ustar (nS j)) ≤ AS j*2 := mul_le_mul ha (by linarith) hb0' (hAS0 j)
      _ ≤ AS j*(nS j:ℝ)^((9:ℝ)/20)*2 := by have := hAS0 j; nlinarith
  -- the source part
  set Rc : ℕ → ℝ := fun j => raiseCost ν (2*mS j+3) with hRcd
  have hRc : Coarse nS Rc := coarse_raiseCost hn ν (dS := fun j => 2*mS j+3)
    (((hmS.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf)))
  have hRc0 : ∀ j,0 ≤ Rc j := fun j => Real.sqrt_nonneg _
  set K2 : ℕ → ℝ := fun j => XχS j*S0S j/Real.sqrt (nS j)+Real.sqrt (b0S j)*Rc j*XS j+b0S j*pS j*XS j with hK2d
  have hK2 : Coarse nS K2 := (hXc.add hn (((Coarse.sqrt' hn hb0c).mul hn hRc).mul hn hXSc)).add hn
    ((hb0c.mul hn hp).mul hn hXSc)
  have hpart2 : Negl nS (fun j => physRowConst ν*(Ustar (nS j)/nS j*srcB (nS j) ν (εS j) (b0S j) (pS j) (XχS j)
      (S0S j) (X j) (iS j) (lS j))) := by
    refine (((negl_Ustar_sqrt hn).mul_coarse hn hK2).mul_coarse hn (Coarse.const hn (physRowConst ν))).mono ?_
    filter_upwards [hXle,npos_eventually hn] with j xl hn1
    have n0 : (0:ℝ) < nS j := by linarith
    have sq1 : 1 ≤ Real.sqrt (nS j) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    have sq0 : 0 < Real.sqrt (nS j) := by linarith
    have hpr := physRowConst_nonneg ν
    have hs0 := srcB_nonneg (nS j) ν (εS j) (b0S j) (pS j) (XχS j) (S0S j) (hX0 j) (hp0 j)
      (mul_nonneg (hXχ0 j) (hS00 j)) (iS j) (lS j)
    have hU0 := Ustar_nonneg (nS j)
    have hK20 : 0 ≤ K2 j := by
      have := hXχ0 j; have := hS00 j; have := hRc0 j; have := hXS0 j; have := hb00 j; have := hp0 j
      simp only [K2]; positivity
    -- `|nε|=\sqrt n\sqrt{b_0}`
    have hne : |(nS j:ℝ)*εS j| = Real.sqrt (nS j)*Real.sqrt (b0S j) := by
      have := neps_div_sqrt (nS j) (hε0 j)
      rw [div_eq_iff sq0.ne'] at this; rw [this]; ring
    -- the source bound
    have hsrc : srcB (nS j) ν (εS j) (b0S j) (pS j) (XχS j) (S0S j) (X j) (iS j) (lS j) ≤
        XχS j*S0S j+Real.sqrt (nS j)*(Real.sqrt (b0S j)*Rc j*XS j)+b0S j*pS j*XS j := by
      have t1 : 0 ≤ XχS j*S0S j := mul_nonneg (hXχ0 j) (hS00 j)
      have t2 : 0 ≤ Real.sqrt (nS j)*(Real.sqrt (b0S j)*Rc j*XS j) := by
        have := hRc0 j; have := hXS0 j; positivity
      have t3 : 0 ≤ b0S j*pS j*XS j := by have := hb00 j; have := hp0 j; have := hXS0 j; positivity
      unfold srcB
      have a1 : (if iS j=0 then (if lS j=0 then XχS j*S0S j else 0) else
          |(nS j:ℝ)*εS j| *(raiseCost ν (2*(iS j-1)+3)*X j (iS j-1) (lS j))) ≤
          XχS j*S0S j+Real.sqrt (nS j)*(Real.sqrt (b0S j)*Rc j*XS j) := by
        split_ifs with h1 h2
        · linarith
        · linarith
        · rw [hne]
          have r1 : raiseCost ν (2*(iS j-1)+3) ≤ Rc j := raiseCost_mono ν (by have := hiS j; omega)
          have x1 : X j (iS j-1) (lS j) ≤ XS j := xl _ _ (by have := hiS j; omega) (hl8 j)
          have := hX0 j (iS j-1) (lS j)
          have : raiseCost ν (2*(iS j-1)+3)*X j (iS j-1) (lS j) ≤ Rc j*XS j :=
            mul_le_mul r1 x1 this (hRc0 j)
          have hsb := Real.sqrt_nonneg (b0S j)
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg sq0.le hsb)]
      have a2 : (if lS j=0 then 0 else |b0S j| *(pS j*X j (iS j) (lS j-1))) ≤ b0S j*pS j*XS j := by
        split_ifs with h1
        · exact t3
        · rw [abs_of_nonneg (hb00 j)]
          have x1 : X j (iS j) (lS j-1) ≤ XS j := xl _ _ (hiS j) ((Nat.cast_le.2 (Nat.sub_le _ _)).trans (hl8 j))
          have := mul_le_mul_of_nonneg_left x1 (mul_nonneg (hb00 j) (hp0 j))
          nlinarith
      linarith
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have e1 : Ustar (nS j)/nS j = Ustar (nS j)/Real.sqrt (nS j)*(1/Real.sqrt (nS j)) := by
      rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt n0.le]
    have hb : XχS j*S0S j+Real.sqrt (nS j)*(Real.sqrt (b0S j)*Rc j*XS j)+b0S j*pS j*XS j ≤ Real.sqrt (nS j)*K2 j := by
      simp only [K2]
      rw [mul_add,mul_add,mul_div_cancel₀ _ sq0.ne']
      have := hb00 j; have := hp0 j; have := hXS0 j
      nlinarith [mul_le_mul_of_nonneg_left sq1 (mul_nonneg (mul_nonneg (hb00 j) (hp0 j)) (hXS0 j))]
    calc physRowConst ν*(Ustar (nS j)/nS j*srcB (nS j) ν (εS j) (b0S j) (pS j) (XχS j) (S0S j) (X j) (iS j) (lS j))
        ≤ physRowConst ν*(Ustar (nS j)/nS j*(Real.sqrt (nS j)*K2 j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsrc.trans hb) (by positivity)) hpr
      _ = Ustar (nS j)/Real.sqrt (nS j)*K2 j*physRowConst ν := by
          rw [e1]; field_simp
  refine (hpart1.add hn hpart2).mono (Eventually.of_forall fun j => le_of_eq ?_)
  congr 1

theorem readTB_mono_S0 (ν : ℝ) (n i l : ℕ) (ε b0 B C p Xχ Gn Sa : ℝ) {S0n S0n' : ℝ} (hXχ : 0 ≤ Xχ)
    (h : S0n ≤ S0n') : readTB ν n i l ε b0 B C p Xχ Gn Sa S0n ≤ readTB ν n i l ε b0 B C p Xχ Gn Sa S0n' := by
  unfold readTB
  have hU : 0 ≤ Ustar n/n := div_nonneg (Ustar_nonneg n) (Nat.cast_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (srcB_mono_S0 _ _ _ _ _ _ _ hXχ h i l) hU) (physRowConst_nonneg ν))

set_option maxHeartbeats 16000000 in
/-- **The cut readings of the summed test levels are negligible along the sequence.** -/
theorem zread_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ βS : ℕ → ℝ,Negl nS βS ∧ (∀ k,0 ≤ βS k) ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (hZ : ∀ q,permL q (slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
          (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i r)=slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
          (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i r)
        {d' : ℕ} (e : MarkLayout (2*i+3+1) d') (u v : Equiv.Perm (Site (nS k) (MS k))) (ic c : Bool),
      cLength (EulerSum.read193 ![u,v] (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) 0 e ![ic,c]
        (symOf (d:=2*i+3) (slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
          (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i r) hZ).val) ≤ βS k := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  obtain ⟨Cg,hCg⟩ := gr_P_cost p C0 hC0
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => testCL c (Hk k) (nS k) with hCLkd
  set pk : ℕ → ℝ := fun k => testp Cg (nS k) with hpkd
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost ν 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  -- the negligible bound
  obtain ⟨C1,hC1,hCL1,hCLc,hpc,-,hX1,-,hXc,hKrc,hqc,-⟩ :=
    test_scale_facts hn (ν:=ν) hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk hH0 hco
  have hsa : ∀ᶠ k in atTop,sak k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))) :=
    hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by unfold Tst; rw [← Real.exp_mul,mul_comm]))
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ cutDegree (nS j) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,1 ≤ nS j := hn.eventually (eventually_ge_atTop 1)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hCLp : ∀ j,0 < testCL c (Hk j) (nS j) := fun j => lt_of_lt_of_le zero_lt_one (hCL1 j)
  have hQ : ∀ j,0 ≤ riseQ ν (testCL c (Hk j) (nS j)) := fun j => by
    unfold riseQ; have := (mixed_cost_pos (ν:=ν) (hCLp j)).le; have := physRowConst_nonneg ν; positivity
  set C2 : ℝ := ℓ1+146+C0 with hC2d
  have hneg := negl_readTest hn ν (C1:=max C1 C2) (C2:=34) (le_max_of_le_left hC1) (by norm_num) hℓ10
    (fun j => mTest (nS j)) (fun j => Pstar (nS j)) (Eventually.of_forall fun j => mTest_lin _) (fun j => le_rfl)
    εS (fun j => testB (nS j)) (fun j => testCL c (Hk j) (nS j)) (fun j => testp Cg (nS j)) (fun _ => 1)
    (fun j => |(nS j:ℝ)*εS j| * raiseCost ν 1) (fun _ => 1) sak
    (fun j => testKr0 ν ℓ1 (testCL c (Hk j) (nS j)) (nS j))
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
    have hX : 0 ≤ 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j))) := by
      have := (mixed_cost_pos (ν:=ν) (hCLp j)).le; have := physRowConst_nonneg ν; positivity
    have hXQ : 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j))) ≤
        riseQ ν (testCL c (Hk j) (nS j)) := by unfold riseQ; linarith
    have e1 : εS j*Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j)))*
        (nS j*testB (nS j))) ≤ Real.sqrt (ℓ1*riseQ ν (testCL c (Hk j) (nS j))*testB (nS j)) := by
      rw [← Real.sqrt_sq (hε0 j),← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hb := hB0 j
      have h1 : εS j^2*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j)))*
          (nS j*testB (nS j))) = ((nS j:ℝ)*εS j^2)*(2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j))))*testB (nS j) := by ring
      rw [h1]
      have := mul_le_mul (hnε1 j) hXQ hX hℓ10
      exact mul_le_mul_of_nonneg_right this hb
    have hi' : (((2*i+3:ℕ):ℝ)+1) ≤ 2*(mTest (nS j):ℝ)+4 := by
      have : (i:ℝ)+1 ≤ mTest (nS j) := by exact_mod_cast hi
      push_cast; linarith
    calc εS j*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j)))*(nS j*testB (nS j))))
        = (((2*i+3:ℕ):ℝ)+1)*(εS j*Real.sqrt (2*(physRowConst ν*physRowConst ν)*
          (13*EulerSum.mixedCost44 ν (testCL c (Hk j) (nS j)))*(nS j*testB (nS j)))) := by ring
      _ ≤ (2*(mTest (nS j):ℝ)+4)*Real.sqrt (ℓ1*riseQ ν (testCL c (Hk j) (nS j))*testB (nS j)) :=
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
  set supS : ℕ → ℝ := fun j => ((range (mTest (nS j)+1)) ×ˢ (range (Pstar (nS j)+1))).sup' ⟨(0,0),by simp⟩
      (fun il => readTB ν (nS j) il.1 il.2 (εS j) ((nS j:ℝ)*εS j^2) (testB (nS j)) (testCL c (Hk j) (nS j))
        (testp Cg (nS j)) 1 1 (sak j) (|(nS j:ℝ)*εS j| * raiseCost ν 1)) with hsupd
  have hm0 : ∀ x : ℝ,0 ≤ max x 0 := fun x => le_max_right _ _
  refine ⟨fun k => ((Pstar (nS k):ℝ)+1)*max (supS k) 0,?_,fun k => mul_nonneg (by positivity) (hm0 _),?_⟩
  · refine (hneg.mul_coarse hn (coarse_Pstar1 hn)).mono (Eventually.of_forall fun k => ?_)
    have hmx : max (supS k) 0 ≤ |supS k| := max_le (le_abs_self _) (abs_nonneg _)
    rw [abs_mul,abs_mul,abs_of_nonneg (hm0 _)]
    nlinarith [abs_nonneg ((Pstar (nS k):ℝ)+1),abs_nonneg (supS k),
      mul_le_mul_of_nonneg_left hmx (abs_nonneg ((Pstar (nS k):ℝ)+1))]
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  filter_upwards [e1,e4,hdat] with k h1 h4 hd
  intro G hG hG1 i hi r hr hZ d' e u v ic c
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  have hB1 : 1 ≤ Bk k := one_le_testB _
  have hBp : 0 < Bk k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  have hH := hH0 k
  have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec (TLk k/nS k) (by simp only [TLk]; positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
  have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith [hTst1 k])
  have hpk : ∀ i ≤ mk k,∀ v,‖grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) (Hk k) (a k) (τ k)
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
  have hS0b : ‖(((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G‖ ≤
      S0bk k := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((riseL_le p (hε0 k) (hs k) 1 G).trans (by rw [hG1,mul_one])) (abs_nonneg _)
  have hSsym : ∀ q,permL q ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)=
      (((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G := fun q => by
    simp only [ContinuousLinearMap.smul_apply,map_smul,permL_rise]
  have hχc : Continuous (testChi (Bk k)) :=
    continuous_iff_continuousAt.2 fun r => (testChi_hasDerivAt (Bk k) r).continuousAt
  have hR : ∀ i ≤ mk k,∀ l ≤ Pk k,readTB ν (nS k) i l (εS k) (b0k k) (Bk k) (CLk k) (pk k) 1 ‖G‖ (sak k)
      ‖(((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G‖ ≤
      max (supS k) 0 := by
    intro i hi l hl
    rw [hG1]
    refine (readTB_mono_S0 ν _ i l _ _ _ _ _ _ _ _ zero_le_one hS0b).trans (le_trans ?_ (le_max_left _ _))
    exact Finset.le_sup'_of_le _ (b:=(i,l)) (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hi),
      mem_range.2 (Nat.lt_succ_of_le hl)⟩) le_rfl
  exact zread_slab p (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k) hχc G hG
    (mk k) (Pk k) (C:=CLk k) (B:=Bk k) (p:=pk k) (Xχ:=1) (Tst:=TLk k) rfl hH hτ' (scTest_nonneg _) hCL hBp.le hp0
    hpk (fun u => testChi_abs_le _ _) le_rfl decayL hUB hSsym hR i hi r hr e u v ic c

end seq

end
end SlabHeat3D
