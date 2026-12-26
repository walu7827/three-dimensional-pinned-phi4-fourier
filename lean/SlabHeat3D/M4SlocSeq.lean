import SlabHeat3D.M4WeightDiff
import SlabHeat3D.M4KerTail
import SlabHeat3D.M4RetEps
import SlabHeat3D.M4DirSymNorm
import SlabHeat3D.QuantPeak

/-!
# M4: the local part of the slab weight, uniformly in the slab

The constants of le:dir-return for the local part `S_loc` of the slab weight `S_s`
(`symA=symAL+n^{-1}\sum hcorr`): `Ψ,Φ` and `S_loc` have exponential row and column sums
(`roots_loc`, `sloc_cloc`), `‖S_s-S_loc‖\le|τ||S|K_A/n` (`ss_sloc_norm`, `sym_norm`), and the
marked-leg kernel of `S_loc` decays like `kerG` on `[0,Bn]` (`ker_decay_S`, `kerA_le`) with the
decay constant `e^{c(1+B)}` of `slab_position_decay_q` and `‖U^{-1}‖\le1/ν` (`hinv_norm`).
All constants are fixed before the slab.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set FiniteMin
open scoped Matrix.Norms.L2Operator

theorem kerG_mono_a {L mc a a' σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (ha : 0 ≤ a) (haa : a ≤ a') (t : ℝ) :
    kerG L mc a σ t ≤ kerG L mc a' σ t := by
  unfold kerG
  have h1 : 0 ≤ L*(mc*(1+|t|)^(-((14:ℝ)/13))) := by positivity
  have h2 : a^4 ≤ a'^4 := pow_le_pow_left₀ ha haa 4
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg σ)) h1

set_option maxHeartbeats 4000000 in
/-- **The local part of the slab weight, uniformly in the slab.** -/
theorem sloc_seq {ι : Type} [DecidableEq ι] {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) {A : ℝ} (hA : 0 ≤ A)
    (R0 : ℕ) (τ Cn δb : ℝ) {KH : ℝ} (hKH : 0 ≤ KH) {Am : ℝ} (hAm : 0 ≤ Am) :
    ∃ μs κR κS KA Lk E cd : ℝ,0<μs ∧ 0 ≤ κR ∧ 0 ≤ κS ∧ 0 ≤ KA ∧ 0 ≤ Lk ∧ 0<E ∧ 0 ≤ cd ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → ε ≤ E → (n:ℝ) ≤ Am*M → 2*(R0+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
      (∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i)) →
    let U := hartreeEnergyRoot n M p zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    ∀ (Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (cb : ℕ → ℝ),(∀ l,|cb l| ≤ KH) →
      Hb=∑ l ∈ range (2*R0+3),cb l • faceHM B l →
    ∀ t ∈ Icc 0 T0,
    let Sl := (1/2:ℝ) • ((1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))+
      (1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))ᵀ)
    let Ss := (1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))+
      (1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))ᵀ)
    CLoc (fromBlocks U⁻¹ 0 0 0) μs κR ∧ CLoc (fromBlocks Uᵀ 0 0 1) μs κR ∧ CLoc Sl μs κS ∧
      ‖Ss-Sl‖ ≤ |τ| *(S.card*KA)/n ∧
      ∀ {σ : ℝ},0 ≤ σ → ‖Sl‖ ≤ σ → ∀ {Bt : ℝ},0 ≤ Bt → ∀ s ∈ Icc 0 (Bt*n),
        ‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (energyDriftMatrix U)ᵀ s) x y :
          Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤
          kerG Lk (mixedCost44 ν (Real.exp (cd*(1+Bt)))) (1/ν) σ s ∧
        ‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (energyDriftMatrix U)ᵀ s) x y :
          Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)*(flowMat (energyDriftMatrix U)ᵀ s)ᵀ‖ ≤
          kerG Lk (mixedCost44 ν (Real.exp (cd*(1+Bt)))) (1/ν) σ s := by
  obtain ⟨μ,hμ,κ,hκ,hrl⟩ := roots_loc p
  obtain ⟨KA,hKA,hsym⟩ := sym_norm p he00 S T0 hc A R0
  obtain ⟨E,cd,hE,hE4,hcd,hdec⟩ := slab_position_decay_q p hAm
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  set Cc := ∑ i ∈ S,(C1 i+C3 i)
  have hCc : 0 ≤ Cc := sum_nonneg fun i _ => add_nonneg (hC1 i) (hC3 i)
  have hle : ∀ i ∈ S,C1 i ≤ Cc ∧ C3 i ≤ Cc := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => add_nonneg (hC1 j) (hC3 j)) hi
    exact ⟨by linarith [hC3 i],by linarith [hC1 i]⟩
  set κS := slocK μ κ κ Cc A KH τ Cn δb R0 (2*R0+3) (2*R0+4) S.card
  have hκS : 0 ≤ κS := slocK_nonneg hμ hκ hκ hCc hA hKH _ _ _ _
  set Lk := 2*(κ*κS*κ*(2*(1+1/μ))^3)
  have hLk : 0 ≤ Lk := by have := one_div_nonneg.2 hμ.le; positivity
  refine ⟨μ,κ,κS,KA,Lk,E,cd,hμ,hκ,hκS,hKA,hLk,hE,hcd,?_⟩
  intro n M _ ε hε hs he0 hεE hnA hR fE fO hpt hkl U B Hb cb hcb hHb t ht Sl Ss
  obtain ⟨hU,hΨ,hΦ,hB⟩ := hrl n M hε hs
  obtain ⟨-,hKAt⟩ := hsym n M ε hε hs he0 hR hpt t ht
  have hcS : ∀ i ∈ S,∀ x,0 ≤ x → x ≤ 1 → |c i (t,x)| ≤ Cc ∧ |d i (t,x)| ≤ Cc := fun i hi x h0 h1 =>
    ⟨((hB1 i t ht x ⟨by linarith,by linarith⟩).1).trans (hle i hi).1,
      ((hB3 i t ht x ⟨by linarith,by linarith⟩).1).trans (hle i hi).2⟩
  have hSl : CLoc Sl μ κS := sloc_cloc hμ hU hB hκ hκ hCc hA hKH S c d fE fO t hcS hkl Hb (2*R0+3) cb hcb hHb
    (2*R0+4)
  have hd : ‖Ss-Sl‖ ≤ |τ| *(S.card*KA)/n :=
    ss_sloc_norm U ν S c d fE fO t τ Cn δb Hb ((B^(2*R0+4))ᵀ*B^(2*R0+4)) hKAt
  refine ⟨hΨ,hΦ,hSl,hd,fun {σ} hσ hSlσ {Bt} hBt s hs' => ?_⟩
  have decay : ∀ u ∈ Icc (0:ℝ) (Bt*n),positionMaximum U U⁻¹ u ≤ Real.exp (cd*(1+Bt))*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => hdec Bt hBt n M hnA ε hε hεE hs u hu.1 hu.2
  have hloc : ∀ i q l,|physCoef U (Slᵀ *ᵥ energyPositionRow U⁻¹ i) q l| ≤ (κ*κS*κ)*Real.exp (-(μ*slabDistance i l)) :=
    fun i q l => sloc_phys hμ.le hκ hκS hΨ hΦ hSl i q l
  have hk0 : 0 ≤ κ*κS*κ := by positivity
  have hmc : 0 ≤ mixedCost44 ν (Real.exp (cd*(1+Bt))) := (mixed_cost_pos (Real.exp_pos _)).le
  have hinv := hinv_norm (n:=n) (M:=M) p hε hs
  have h1 := ker_decay_S p hε hs (Real.exp_pos _) decay hσ hSlσ hk0 hμ hloc hs'.1 hs'.2
  have h2 := kerA_le p hε hs (Real.exp_pos _) decay hσ hSlσ hk0 hμ hloc hs'.1 hs'.2
  have hm := kerG_mono_a (σ:=σ) hLk hmc (norm_nonneg _) hinv s
  exact ⟨h1.trans hm,h2.trans hm⟩

end SlabHeat3D
