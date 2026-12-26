import SlabHeat3D.M4TestLevels
import SlabHeat3D.M4SlocSeq
import SlabHeat3D.M4DirSlabEnds
import SlabHeat3D.M4LongWindow
import SlabHeat3D.M4StrictUnit
import SlabHeat3D.M4Ret2FrzP
import SlabHeat3D.M4WeightCont

/-!
# M4: the weights of the energy along the sequence

The inputs of `slab_energy_iter` that do not involve the tensors, on one sequence of slabs with
`b_0\in[b_-,b_+]`, `b_->0`: the weights `\mathcal S_s,\mathcal S_n` of le:dir-level built from the
strict symbol of `strict_unit` and the face kernels of `trig_kernels_loc` (`test_levels`), their
local part `\mathcal S_l` and the kernel bound `kerG` (`sloc_seq`), the long return window
(`long_window`) and the endpoint comparisons (`slab_ends`) (`weights_seq`). The norm bound at the
corner `T_1` follows by continuity (`norm_le_at_corner`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor Filter Topology Set FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem norm_le_at_corner {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) {T0 T1 c : ℝ}
    (hT1 : 0<T1) (hT10 : T1<T0) (h : ∀ t ∈ Icc 0 T0,t ≠ T1 → ‖f t‖ ≤ c) : ∀ t ∈ Icc 0 T0,‖f t‖ ≤ c := by
  intro t ht
  by_cases e : t=T1
  · subst e
    have hc : ContinuousWithinAt (fun s => ‖f s‖) (Ioo 0 t) t := (hf.norm.continuousAt).continuousWithinAt
    have hcl : t ∈ closure (Ioo 0 t) := by rw [closure_Ioo hT1.ne]; exact ⟨hT1.le,le_rfl⟩
    exact ContinuousWithinAt.closure_le (f:=fun s => ‖f s‖) (g:=fun _ => c) hcl hc continuousWithinAt_const
      fun s hs => h s ⟨hs.1.le,hs.2.le.trans hT10.le⟩ hs.2.ne
  · exact h t ht e

theorem ptSum_max {M : ℕ} {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (h : PtSum A R f) : PtSum (max A 0) R f := by
  obtain ⟨ι,F,a,h',e,hs,hr⟩ := h
  exact ⟨ι,F,a,h',e,hs.trans (le_max_left _ _),hr⟩

theorem kLoc_max {M : ℕ} {A : ℝ} {R : ℕ} {f : ℤ → Face M → ℝ} (h : KLoc R A f) : KLoc R (max A 0) f :=
  ⟨h.1,fun d y => (h.2.1 d y).trans (le_max_left _ _),h.2.2⟩

theorem Ustar_le_self {n : ℕ} (hn : 1 ≤ (n:ℝ)) : Ustar n ≤ n := by
  unfold Ustar
  calc (n:ℝ)^((1:ℝ)/10000) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = n := Real.rpow_one _

theorem tendsto_Ustar {nS : ℕ → ℕ} (hn : Tendsto nS atTop atTop) : Tendsto (fun k => Ustar (nS k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).comp (tendsto_natCast_atTop_atTop.comp hn)

set_option maxHeartbeats 8000000 in
/-- **The weights of the energy along the sequence.** -/
theorem weights_seq {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he0p : 0<e0) {bm bp : ℝ} (hbm : 0<bm)
    (hbmp : bm ≤ bp) (b0S : ℕ → ℝ) (hb0S : ∀ k,b0S k ∈ Icc bm bp)
    (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ) (hn : Tendsto nS atTop atTop) {Am : ℝ} (hAm : 0 ≤ Am)
    (hM : ∀ k,(nS k:ℝ) ≤ Am*MS k) (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0))
    {ℓ1 : ℝ} (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) :
    ∃ T0 T1 ξ ξl q1 q0 : ℝ,0<T1 ∧ T1<T0 ∧ 0<ξ ∧ ξ<1 ∧ ξ ≤ ξl/2 ∧ 0<ξl ∧ 1+ξ ≤ q1 ∧ 0 ≤ q0 ∧ q0 ≤ 1-ξ ∧
    ∃ τ K δ Cf D0 κe KX KC sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 Kend Lk mc cA : ℝ,
      0<τ ∧ 0 ≤ K ∧ 0<δ ∧ 0 ≤ Cf ∧ 0 ≤ D0 ∧ 0 ≤ κe ∧ 0 ≤ KX ∧ 0 ≤ KC ∧ 0 ≤ sa ∧ 0 ≤ Hh ∧ 0 ≤ Bd ∧ 0 ≤ κg ∧
      0<τg ∧ 0 ≤ Qg ∧ 0 ≤ Bd1 ∧ 0 ≤ κ1 ∧ 0<τ1 ∧ 0 ≤ Q1 ∧ 0 ≤ κ2 ∧ 0<τ2 ∧ 0 ≤ Q2 ∧ 0 ≤ Kend ∧ 0 ≤ Lk ∧
      0 ≤ mc ∧ 2 ≤ cA ∧
    ∃ μs κR κS KW cd : ℝ,0<μs ∧ 0 ≤ κR ∧ 0 ≤ κS ∧ 0 ≤ KW ∧ 0 ≤ cd ∧ mc=mixedCost44 ν (Real.exp (cd*(1+1))) ∧
    ∃ T : ℝ,1 ≤ T ∧ ∀ᶠ k in atTop,
    ∃ Sn Ss Sn' Ss' Sl : ℝ → Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,Continuous Sn ∧ Continuous Ss ∧
      (∀ t ∈ Icc 0 T0,t ≠ T1 → (Sn t).PosSemidef ∧ (Ss t).PosSemidef ∧
        (Ss t-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)).PosSemidef ∧ ‖Sn t‖ ≤ 2 ∧ ‖Ss t‖ ≤ 2 ∧ ‖Sl t‖ ≤ 2 ∧
        ‖Sn t-Ss t‖ ≤ κe/(nS k:ℝ)) ∧
      (∀ t ∈ Ioo 0 T0,t ≠ T1 → EDeriv Sn (Sn' t) t ∧ EDeriv Ss (Ss' t) t ∧ (Sn t)ᵀ=Sn t ∧ (Ss t)ᵀ=Ss t) ∧
      (∀ t ∈ Ioo 0 T0,∀ s ∈ Icc T (Ustar (nS k)),
        ‖(Matrix.of fun x y => newKer (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (Sl t*flowMat (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ s) x y : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)*(flowMat (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ s)ᵀ‖ ≤
          kerG Lk mc (1/ν) 2 s ∧ kerG Lk mc (1/ν) 2 s ≤ cA) ∧
      12*b0S k*(∫ s in T..Ustar (nS k),kerG Lk mc (1/ν) 2 s) ≤ ξl/4 ∧
      (∀ t ∈ Icc 0 T0,CLoc (fromBlocks (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 0 0 0) μs κR ∧ CLoc (fromBlocks (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))ᵀ 0 0 1) μs κR ∧
        CLoc (Sl t) μs κS ∧ ‖Ss t-Sl t‖ ≤ KW/(nS k:ℝ) ∧ ‖Sl t‖ ≤ 2 ∧
        ∀ Bt : ℝ,0 ≤ Bt → ∀ s ∈ Icc 0 (Bt*nS k),
          ‖(Matrix.of fun x y => newKer (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (Sl t*flowMat (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ s) x y : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)‖ ≤
            kerG Lk (mixedCost44 ν (Real.exp (cd*(1+Bt)))) (1/ν) 2 s) ∧
      (∀ T',T ≤ T' → ∀ {ι'' : Type} [Fintype ι''] (H' : ℝ) (a' τ' : ι'' → ℝ) (z' : ι'' → ℤ × ℤ),
        (∀ (s : Bool) (w : SlabWave),‖dT ν T' w s-∑ i,(a' i:ℂ)*Complex.exp (Complex.I*(τ' i*(waveSign s*om ν w)))*
          (fourier (z' i).1 w.2.1*fourier (z' i).2 w.2.2)‖ ≤ T'^(-2:ℝ)) →
        (∃ ρ : ι'' ≃ ι'',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=(-(z' i).1,(z' i).2)) →
        (∃ ρ : ι'' ≃ ι'',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=((z' i).1,-(z' i).2)) →
        0 ≤ H' → (∀ i,|τ' i| ≤ H') →
        let Rm := fun (i : ℕ) (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)) =>
          testRem ν i (nS k) (εS k) τ K δ Cf D0 (b0S k) κe KC KX sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T
            (∑ i,|a' i|) H' T' ‖Z‖ ‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖ ‖cSum (perGen ν (nS k) (MS k)) Z‖
        (∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
          ∀ (Rise Rs Er Esw : ℝ),|Rise-Rs| ≤ Esw →
          Rs ≤ (b0S k)*inner ℝ Z ((∫ t' in (0)..T,retG (Ss t) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) i t') Z)+Er →
          -∑ h,wLeg (Sn t) h (Sn' t) Z+2*inner ℝ (prodOp (fun _ => Sn t) Z) ((nS k:ℝ) • cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z)+
            2*(b0S k)*inner ℝ (prodOp (fun _ => Sn t) Z) (grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) H' a' τ' z' (2*i+4) Z)+2*Rise ≤
          -ξl*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn t) Z) Z+(Rm i Z+2*(Er+Esw))) ∧
        ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
          -∑ h,wLeg (Ss t) h (Ss' t) Z+2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z)+
            2*(b0S k)*inner ℝ (prodOp (fun _ => Ss t) Z) (grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) H' a' τ' z' (2*i+4) Z) ≤
          -ξl*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss t) Z) Z+Rm i Z) ∧
      ∀ {j : ℕ} (Z : Ten (SlabCoord (Site (nS k) (MS k))) j),
        q1^j*‖Z‖^2-j*3^j*(Kend*(‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖+‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖^2)) ≤ inner ℝ (prodOp (fun _ => Ss 0) Z) Z ∧
        inner ℝ (prodOp (fun _ => Ss T0) Z) Z ≤ q0^j*‖Z‖^2+j*3^j*(Kend*(‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖+‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖^2)) := by
  classical
  obtain ⟨T0,hT0,T1,hT1m,ι,S,TE,TO,BT,c,d,hT,hBT,hS0,hc,κ,hκ,hκ1,hsu⟩ := strict_unit p hbm hbmp
  have hTif : ∀ i x,(if i ∈ S then TE i x else 0)=TE i x := fun i x => by
    split_ifs with h; · rfl
    · rw [(hS0 i h).1]; rfl
  have hOif : ∀ i x,(if i ∈ S then TO i x else 0)=TO i x := fun i x => by
    split_ifs with h; · rfl
    · rw [(hS0 i h).2]; rfl
  obtain ⟨A0,BT',R0,-,-,hker⟩ := trig_kernels_loc S TE TO (fun i _ => hT i)
  set A := max A0 0 with hAd
  have hA : 0 ≤ A := le_max_right _ _
  obtain ⟨τ,ξt,hτ0,hτ1,hξt,Cn,δb,KH,hKH,hδb,hδbc,hTev⟩ := test_levels p he0 he0p S TE TO hT hBT T0 hc
    (b:=fun t x k => ∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k))) (fun _ _ _ => rfl)
    hκ hbm.le hbmp (fun τ hτ => (hsu τ hτ).2.2.2) R0 hA b0S hb0S nS MS εS hn hAm hM hε0 hs hε hnε
  obtain ⟨μs,κR,κS,KA,Lk,E,cd,hμs,hκR,hκS,hKA,hLk,hE,hcd,hsl⟩ :=
    sloc_seq p he0p.le S T0 hc hA R0 τ Cn δb hKH hAm
  set mc := mixedCost44 ν (Real.exp (cd*(1+1))) with hmcd
  have hmc : 0 ≤ mc := (mixed_cost_pos (Real.exp_pos _)).le
  have hlw := long_window (L:=Lk) (mc:=mc) (a:=1/ν) (σ:=2) hLk hmc (hbm.le.trans hbmp) (half_pos hξt)
  obtain ⟨T,⟨⟨hT0',K,δ,Cf,D0,κe,KX,bF,KC,hK,hδ,hCf,hD0,hκe,hKX,hbF,hKC,sa,Hh,Bd,κg,τg,Qg,Bd1,κ1,τ1,Q1,κ2,τ2,Q2,
    hsa,hHh,hBd,hκg,hτg,hQg,hBd1,hκ1',hτ1',hQ1,hκ2,hτ2,hQ2,hk⟩,-,hlw⟩,hT1'⟩ := ((hTev.and hlw).and (eventually_ge_atTop 1)).exists
  obtain ⟨c1,η₀,e1,hc1,hη₀,he1,N,hend⟩ := slab_ends p he0 he0p.le S (fun i => ⟨(hT i).2.2.1,(hT i).2.2.2⟩) T0
    hT0.le hc (b:=fun t x k => ∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k))) (fun _ _ _ => rfl)
    A R0 hτ0 hτ1 hκ hκ1
    (fun x h0 h1 k => by have := (hsu 1 ⟨zero_le_one,le_rfl⟩).2.1 x h0 h1 k; simp only [one_mul,mul_one] at this; linarith)
    (fun x h0 h1 k => by have := (hsu 1 ⟨zero_le_one,le_rfl⟩).2.2.1 x h0 h1 k; simp only [one_mul,mul_one] at this; linarith)
    hδb hδbc
  have hκτ : 0 < κ*τ := mul_pos hκ hτ0
  have hκτ1 : κ*τ ≤ 1 := by nlinarith
  set ξ := min (κ*τ/4) (ξt/4) with hξd
  have hξ0 : 0 < ξ := lt_min (by linarith) (by linarith)
  have hξa : ξ ≤ κ*τ/4 := min_le_left _ _
  have hξb : ξ ≤ ξt/4 := min_le_right _ _
  set Kend := c1+|τ*Cn| *KH*∑ l ∈ range (2*R0+5),driftCost ν 1^(2*l) with hKendd
  have hKend : 0 ≤ Kend := by
    have : 0 ≤ ∑ l ∈ range (2*R0+5),driftCost ν 1^(2*l) := sum_nonneg fun l _ => by rw [pow_mul]; positivity
    have := abs_nonneg (τ*Cn)
    positivity
  set cA := max 2 (Lk*mc*((1/ν)^4*2^2)) with hcAd
  refine ⟨T0,T1,ξ,ξt/2,1+κ*τ/4,1-κ*τ/4,hT1m.1,hT1m.2,hξ0,by linarith,by linarith,half_pos hξt,by linarith,
    by linarith,by linarith,τ,K,δ,Cf,D0,κe,KX,KC,sa,Hh,Bd,κg,τg,Qg,Bd1,κ1,τ1,Q1,κ2,τ2,Q2,Kend,Lk,mc,cA,
    hτ0,hK,hδ,hCf,hD0,hκe,hKX,hKC,hsa,hHh,hBd,hκg,hτg,hQg,hBd1,hκ1',hτ1',hQ1,hκ2,hτ2,hQ2,hKend,hLk,hmc,le_max_left _ _,
    μs,κR,κS,|τ| *(S.card*KA),cd,hμs,hκR,hκS,by positivity,hcd,rfl,T,hT1',?_⟩
  have ev1 : ∀ᶠ k in atTop,N ≤ nS k := hn.eventually (eventually_ge_atTop N)
  have hmin : 0 < min (min e0 e1) (min E (η₀*ν^2/3)) :=
    lt_min (lt_min he0p he1) (lt_min hE (div_pos (mul_pos hη₀ (pow_pos p 2)) (by norm_num)))
  have ev2 : ∀ᶠ k in atTop,εS k < min (min e0 e1) (min E (η₀*ν^2/3)) := hε.eventually (gt_mem_nhds hmin)
  have ev3 : ∀ᶠ k in atTop,2*R0+2 ≤ nS k := hn.eventually (eventually_ge_atTop _)
  have ev4 : ∀ᶠ k in atTop,|τ| *(S.card*KA)/(nS k:ℝ) ≤ 1/4 :=
    ((tendsto_const_div_atTop_nhds_zero_nat (|τ| *(S.card*KA))).comp hn).eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  have ev5 : ∀ᶠ k in atTop,T ≤ Ustar (nS k) := (tendsto_Ustar hn).eventually (eventually_ge_atTop T)
  filter_upwards [hk,ev1,ev2,ev3,ev4,ev5] with k hk1 hN hεk hRk hτk hUk
  have hε1 : εS k ≤ e0 := hεk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : εS k ≤ e1 := hεk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : εS k ≤ E := hεk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : εS k ≤ η₀*ν^2/3 := hεk.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn1 : (1:ℝ) ≤ nS k := by exact_mod_cast (show 1 ≤ nS k by omega)
  obtain ⟨fE,fO,hf1,hf2,hf3⟩ := hker (MS k)
  have hper := hf3 (nS k) (by omega)
  have hpE : ∀ i,∀ k' : SlabGrid (nS k) (MS k),perHat (wrapP (fE i)) k'=TE i (gwv k') := fun i k' => by
    rw [hper.1 i k',hTif]
  have hpO : ∀ i,∀ k' : SlabGrid (nS k) (MS k),perHat (wrapP (fO i)) k'=-Complex.I*TO i (gwv k') := fun i k' => by
    rw [hper.2 i k',hOif]
  have hPt : ∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i) := fun i => ⟨ptSum_max (hf1 i).1,ptSum_max (hf1 i).2.1⟩
  have hKl : ∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i) := fun i _ => ⟨kLoc_max (hf2 i).1,kLoc_max (hf2 i).2⟩
  obtain ⟨Hb,hHbT,hHbbil,⟨cb,hcb,hHbe⟩,hW1,hW2,hlast⟩ :=
    hk1 (fE:=fE) (fO:=fO) hPt (fun i => (hf1 i).2.2.1) (fun i => (hf1 i).2.2.2) hKl hpE hpO
  have hsl1 := hsl (nS k) (MS k) (εS k) (hε0 k) (hs k) hε1 hε3 (hM k) (by omega) hPt hKl Hb cb hcb hHbe
  set U := hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k) with hUd
  set Bm := (energyDriftMatrix U)ᵀ with hBmd
  set Hr := fun r : Fin 3 → Option ({i // i ∈ S} × Bool) =>
    HmC (n:=nS k) (M:=MS k) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T) with hHrd
  set Kc := fun t => (12*(b0S k)) • ∑ r,posJ (n:=nS k) (M:=MS k)
    (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r with hKcd
  set Kc' := fun t => (12*(b0S k)) • ∑ r,posJ (n:=nS k) (M:=MS k)
    (fun x => phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
      phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
      phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x)*Hr r with hKc'd
  set SsF := fun t => (1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((Bm^(2*R0+4))ᵀ*Bm^(2*R0+4))))+
    (1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((Bm^(2*R0+4))ᵀ*Bm^(2*R0+4))))ᵀ) with hSsFd
  set SlF := fun t => (1/2:ℝ) • ((1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((Bm^(2*R0+4))ᵀ*Bm^(2*R0+4))))+
    (1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((Bm^(2*R0+4))ᵀ*Bm^(2*R0+4))))ᵀ) with hSlFd
  set SnF := fun t => SsF t+(1/(nS k:ℝ)) • symP (Kc t) with hSnFd
  set SsF' := fun t => (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ) with hSsF'd
  set SnF' := fun t => SsF' t+(1/(nS k:ℝ)) • symP (Kc' t) with hSnF'd
  obtain ⟨hSsc,hSnc⟩ := slab_weights_cont U ν S hc fE fO τ Cn δb (b0S k) Hb ((Bm^(2*R0+4))ᵀ*Bm^(2*R0+4)) Hr
  have hSs74 : ∀ t ∈ Icc 0 T0,‖SsF t‖ ≤ 7/4 :=
    norm_le_at_corner hSsc hT1m.1 hT1m.2 fun t ht hne => (hW2 t ht hne).2.1
  have hSl2 : ∀ t ∈ Icc 0 T0,‖SlF t‖ ≤ 2 := fun t ht => by
    have h1 := (hsl1 t ht).2.2.2.1
    have h2 := hSs74 t ht
    have : ‖SlF t‖ ≤ ‖SsF t‖+‖SsF t-SlF t‖ := by
      have := norm_sub_norm_le (SlF t) (SsF t); rw [norm_sub_rev] at this; linarith
    linarith
  refine ⟨SnF,SsF,SnF',SsF',SlF,hSnc,hSsc,fun t ht hne => ?_,fun t ht hne => ?_,fun t ht s hs' => ?_,?_,?_,?_,?_⟩
  · obtain ⟨-,hP1,hP2,-⟩ := hW1 t ht hne
    obtain ⟨hP3,h74,h74',hdk⟩ := hW2 t ht hne
    exact ⟨hP3,hP1,hP2,h74'.trans (by norm_num),h74.trans (by norm_num),hSl2 t ht,hdk⟩
  · obtain ⟨d1,d2,d3,-⟩ := hlast t ht hne
    exact ⟨d1,d3,d2,(hW1 t ⟨ht.1.le,ht.2.le⟩ hne).1⟩
  · have ht' : t ∈ Icc 0 T0 := ⟨ht.1.le,ht.2.le⟩
    refine ⟨((hsl1 t ht').2.2.2.2 (σ:=2) (by norm_num) (hSl2 t ht') (Bt:=1) zero_le_one s
      ⟨hT0'.trans hs'.1,hs'.2.trans (by rw [one_mul]; exact Ustar_le_self hn1)⟩).2,?_⟩
    exact (kerG_le hLk hmc s).trans (le_max_right _ _)
  · exact hlw (Ustar (nS k)) hUk (b0S k) (hbm.le.trans (hb0S k).1) (hb0S k).2
  · intro t ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := hsl1 t ht
    exact ⟨h1,h2,h3,h4,hSl2 t ht,fun Bt hBt s hs' => (h5 (σ:=2) (by norm_num) (hSl2 t ht) hBt s hs').1⟩
  · intro T' hT' ι'' _ H' a' τ' z' hd hρ1 hρ2 hH' hτ'
    exact ⟨fun t ht hne => ((hlast t ht hne).2.2.2 T' hT' H' a' τ' z' hd hρ1 hρ2 hH' hτ').1,
      fun t ht hne => ((hlast t ht hne).2.2.2 T' hT' H' a' τ' z' hd hρ1 hρ2 hH' hτ').2⟩
  · intro j Z
    have hprof : ∀ i,|3*εS k*(hartreeProfile (nS k) (MS k) p zero_le_one (hε0 k) (hs k) i-0)| ≤ η₀ := fun i => by
      obtain ⟨hv0,hv1⟩ := (physical_hartree_self_consistent (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (hs k)).1 i
      rw [sub_zero,abs_of_nonneg (by have := hε0 k; positivity)]
      have hν2 : 0 < ν^2 := pow_pos p 2
      calc 3*εS k*hartreeProfile (nS k) (MS k) p zero_le_one (hε0 k) (hs k) i ≤ 3*εS k*(1/ν^2) :=
            mul_le_mul_of_nonneg_left hv1 (by have := hε0 k; positivity)
        _ ≤ 3*(η₀*ν^2/3)*(1/ν^2) := by gcongr
        _ = η₀ := by field_simp
    have h0 : (0:ℝ) ∈ Icc 0 T0 := ⟨le_rfl,hT0.le⟩
    have hT0m : T0 ∈ Icc 0 T0 := ⟨hT0.le,le_rfl⟩
    obtain ⟨-,a1,-,a2⟩ := hW1 0 h0 hT1m.1.ne
    obtain ⟨-,b1,-,b2⟩ := hW1 T0 hT0m hT1m.2.ne'
    exact hend (nS k) hN (MS k) (εS k) (hε0 k) (hs k) hε1 hε2 (by omega) 0 hprof hPt hpE hpO Cn Hb
      (L:=2*R0+5) hKH hHbbil a1 a2 b1 b2 Z

end
end SlabHeat3D
