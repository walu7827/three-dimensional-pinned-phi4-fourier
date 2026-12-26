import SlabHeat3D.M4GeomExp
import SlabHeat3D.M4EnergyErr
import SlabHeat3D.M4TestEnergy3
import SlabHeat3D.M4TestChi
import SlabHeat3D.M4ExpSmallSum
import SlabHeat3D.M4TstarFun
import SlabHeat3D.M4TestScales
import SlabHeat3D.M4WeightsSeq
import SlabHeat3D.M4LastInsSeq
import SlabHeat3D.M4LayerCoarse
import SlabHeat3D.M4FlowLoc
import SlabHeat3D.M4GrP
import SlabHeat3D.M4SlabSizes
import SlabHeat3D.M4EndNegl
import SlabHeat3D.M4KerTail
import SlabHeat3D.M4GrShiftPer
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.QuantPeak
import SlabHeat3D.M4EnergyScales

/-!
# M4: the energy of the growing-degree test along the sequence

technical.tex, the end of the proof of (weak): along the sequence, the weighted energy
`E(r)=\sum_{i\le m}(1+ξ)^{2i+4}‖\sqrt{(2i+4)!}Z_i(r)‖^2` of the test with `‖G‖=1` is bounded by
a constant on `[0,B_*]` and is `e^{-ck}`-small at `r=B_*` (`energy_seq`). The test is the one of
the paper: `b_0=nε^2`, `H=T_*^{C_0}`, the penalties `scTest`, the insertion data of `tstar_fun`,
`χ=χ_0(r/B_*)` with `B_*=\max(1,k)`, `P=P_*`, `m=mTest`. On each slab this is `test_energy3`; the
errors `η_*` are negligible or `e^{-ck}`-small along the sequence (`negl_eta1`, `negl_testRem`,
`expSmall_lastInsB`, `negl_srcEta`, `negl_srcTail`, `negl_endErrB`), summed over the levels
(`expSmall_sum_range`), and the decay `((1-ξ)^4)^N` over `N\approx B_*/(2T_0)` windows is
`e^{-ck}`-small.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The weighted energy of the test at `r`. -/
def testE (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ)
    (G : Ten J 2) (P m : ℕ) (ξ r : ℝ) : ℝ :=
  ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*
    ‖(facW i • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)‖^2

end

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 16000000 in
/-- **The energy of the growing-degree test along the sequence.** -/
theorem energy_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ ξ Ce : ℝ,0<ξ ∧ ξ<1 ∧ ∃ ηS : ℕ → ℝ,ExpSmall nS ηS ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      (∀ r ∈ Icc 0 (testB (nS k)),testE p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k))
          (a k) (τ k) (z k) (testChi (testB (nS k))) G (Pstar (nS k)) (mTest (nS k)) ξ r ≤ Ce) ∧
      testE p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k))
          (a k) (τ k) (z k) (testChi (testB (nS k))) G (Pstar (nS k)) (mTest (nS k)) ξ (testB (nS k)) ≤ ηS k := by
  classical
  -- the size of `nε^2`
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hb0ev : ∀ᶠ k in atTop,(nS k:ℝ)*εS k^2 ∈ Icc (ℓ/2) (2*ℓ) :=
    hnε.eventually (Icc_mem_nhds (by linarith) (by linarith))
  set b0S : ℕ → ℝ := fun k => if (nS k:ℝ)*εS k^2 ∈ Icc (ℓ/2) (2*ℓ) then (nS k:ℝ)*εS k^2 else ℓ with hb0Sd
  have hb0S : ∀ k,b0S k ∈ Icc (ℓ/2) (2*ℓ) := fun k => by
    simp only [b0S]; split_ifs with h
    · exact h
    · exact ⟨by linarith,by linarith⟩
  -- the decay of the position maximum
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  -- the weights
  obtain ⟨T0,T1,ξ,ξl,q1,q0,hT1,hT10,hξ,hξ1,hξL,hξl,hq1,hq0,hq0',τw,Kw,δw,Cf,D0w,κe,KX,KC,sa,Hh,Bd,κg,τg,Qg,Bd1,
    κ1,τ1,Q1,κ2,τ2,Q2,Kend,Lk,mc,cA,hτw,hKw,hδw,hCf,hD0w,hκe,hKX,hKC,hsa,hHh,hBd,hκg,hτg,hQg,hBd1,hκ1,hτ1,hQ1,
    hκ2,hτ2,hQ2,hKend,hLk,hmc,hcA,μs,κR,κS,KW,cd,hμs,hκR,hκS,hKW,hcd,hmcd,T,hT,hwev⟩ :=
    weights_seq p hE0s hE0 (bm:=ℓ/2) (bp:=2*ℓ) (by linarith) (by linarith) b0S hb0S nS MS εS hn
      (Am:=1/aM) (by positivity) hM' hε0 hs hε hnε1
  -- the fixed inputs
  obtain ⟨Cg,hCg⟩ := gr_P_cost p C0 hC0
  obtain ⟨κi,τi,Qi,hκi,hτi,hQi,hins⟩ := ins_coarse p
  obtain ⟨Ac,hAc,hcper⟩ := cper_le p
  obtain ⟨Bd',hBd',hdT⟩ := dT_uniform p
  obtain ⟨μ,hμ,κ,hκ,Cl,hCl,hloc⟩ := flow_hloc p
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  -- the scales of slab `k`
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => Real.exp (c*(1+TLk k/nS k)) with hCLkd
  set C1 : ℝ := Real.exp (c*(1+1)) with hC1d
  set pk : ℕ → ℝ := fun k => Real.exp (max Cg 0*((2*mk k+5:ℕ):ℝ)*Real.log (2+Tst (nS k))) with hpkd
  set Xp : ℕ → ℝ := fun k => Dχ/Bk k with hXpd
  set Kr0k : ℕ → ℝ := fun k => (2*(mk k:ℝ)+4)*Real.sqrt (ℓ1*riseQ ν (CLk k)*Bk k) with hKr0d
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost ν 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  set Lk1 : ℝ := 2*((κR*1*κR)*(2*(1+1/μs))^3) with hLk1d
  set Rdk : ℕ → ℝ := fun k => (nS k:ℝ)^((1:ℝ)/20) with hRdkd
  set Uin : ℕ → ℝ := fun k => ‖(hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹‖ with hUind
  -- one size for the recursion
  obtain ⟨YS,hYc,hYev⟩ : ∃ YS : ℕ → ℝ,Coarse nS YS ∧ ∀ᶠ j in atTop,∀ i ≤ mk j,∀ l ≤ Pk j,
      0 ≤ recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j)) ((nS j:ℝ)*εS j^2*pk j*Bk j)
          (x00 (nS j) ν (εS j) (CLk j) (Bk j) 1 1)) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j))
          ((nS j:ℝ)*εS j^2*pk j*Bk j) (x00 (nS j) ν (εS j) (CLk j) (Bk j) (Xp j) 1)) (scTest (nS j))
          ((nS j:ℝ)*εS j^2) (pk j) 1 (S0bk j) i l ∧
      recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j)) ((nS j:ℝ)*εS j^2*pk j*Bk j)
          (x00 (nS j) ν (εS j) (CLk j) (Bk j) 1 1)) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j))
          ((nS j:ℝ)*εS j^2*pk j*Bk j) (x00 (nS j) ν (εS j) (CLk j) (Bk j) (Xp j) 1)) (scTest (nS j))
          ((nS j:ℝ)*εS j^2) (pk j) 1 (S0bk j) i l ≤ YS j :=
    recF_test hn hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk (fun k => Real.rpow_nonneg (by unfold Tst; positivity) _) hco
  set Fk : ℕ → ℝ := fun k => facW (mk k)*(((Pk k:ℝ)+1)*max (YS k) 0) with hFkd
  -- the errors of slab `k`
  set R1k : ℕ → ℕ → ℝ := fun k i => testRem ν i (nS k) (εS k) τw Kw δw Cf D0w (b0k k) κe KC KX sa Hh Bd κg τg Qg
    Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T (sak k) (Hk k) (Tst (nS k)) (Fk k) (Fk k/Real.sqrt (nS k))
    (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) with hR1kd
  set eta1k : ℕ → ℕ → ℝ := fun k i => eta1B ν i (nS k) (εS k) (R1k k i) (KW/nS k) (Uin k) 2 cA (b0k k)
    (Ustar (nS k)) (ξl/4) (κe/nS k) (Fk k)
    (∑ l ∈ range (Pk k+1),descTestB ν (nS k) i l (εS k) (b0k k) (Bk k) (CLk k) (pk k) 1 (Xp k) (S0bk k) 1
      (sak k) 2 (κR*κS*κR) μs (Rdk k) Cl κ μ Lk (mixedCost44 ν (Real.exp (cd*(1+Bk k)))) (1/ν) (Uin k)
      (KW/nS k) (Kr0k k) (scTest (nS k))) with heta1kd
  set qk : ℕ → ℕ → ℝ := fun k i => testRho ν (2*i+4) (nS k) (εS k) (sak k) (Hk k) Qi κi τi Bd' (Tst (nS k))
    (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) with hqkd
  set lastk : ℕ → ℕ → ℝ := fun k i => lastInsB (b0k k) 2
    (lastSrcC (nS k) (b0k k) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν C1) (srcK1 ν (CLk k)) (Xp k) 1 (Bk k) (nS k))
    (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG Lk1 (mixedCost44 ν C1) (Uin k) 1 s))
    (∑ i' ∈ range i,∑ l ∈ range (Pk k+1),descTestB ν (nS k) i' l (εS k) (b0k k) (Bk k) (CLk k) (pk k) 1 (Xp k)
      (S0bk k) 1 (sak k) 1 (κR*1*κR) μs (Rdk k) Cl κ μ Lk1 (mixedCost44 ν (CLk k)) (1/ν) (Uin k) 0 (Kr0k k)
      (scTest (nS k)))
    (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (Bk k) i (Pk k) with hlastkd
  set srck : ℕ → ℝ := fun k => srcEtaB (nS k) (b0k k) 1 (wS 2 (κR*κS*κR) μs 1) (srcK1 ν (CLk k)) (Xp k) 1 (Bk k)
      (∑ m ∈ range (Pk k),(((1+3:ℕ):ℝ)*sak k)^(m+1)) ((κe+KW)/nS k) 2 (Fk k) (S0bk k)+
    srcTailB (nS k) (b0k k) 1 (wS 2 (κR*κS*κR) μs 1) (srcK1 ν C1) (srcK1 ν (CLk k)) (Xp k) 1 (Bk k) (nS k) with hsrckd
  set η0S : ℕ → ℝ := fun k => ∑ i ∈ range (mk k),max (eta1k k i) 0+
    ∑ i ∈ range (mk k+1),(max (R1k k i) 0+max (lastk k i) 0)+max (srck k) 0 with hη0Sd
  set endk : ℕ → ℝ := fun k => slabEndErr (mk k) (fun i => endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k))
    (fun i => endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k)) (fun _ => Fk k) (κe/nS k) 2 with hendkd
  set ηk : ℕ → ℝ := fun k => ((2*((mk k:ℝ)+1)+1)*η0S k)*T0+endk k with hηkd
  have hηkE : ExpSmall nS ηk :=
    test_eta_small hn p hℓ10 εS hε0 hnε1 hc hDχ0 hC0 Hk (fun k => Real.rpow_nonneg (by unfold Tst; positivity) _) hco
      sak (fun k => sum_nonneg fun _ _ => abs_nonneg _) (hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by
        unfold Tst; rw [← Real.exp_mul,mul_comm]))) Uin
      (fun k => ⟨norm_nonneg _,hinv_norm p (hε0 k) (hs k)⟩) YS hYc 
      (by first | exact hτw | exact hτw.le | linarith [hτw])
      (by first | exact hKw | exact hKw.le | linarith [hKw])
      (by first | exact hδw | exact hδw.le | linarith [hδw])
      (by first | exact hCf | exact hCf.le | linarith [hCf])
      (by first | exact hD0w | exact hD0w.le | linarith [hD0w])
      (by first | exact hκe | exact hκe.le | linarith [hκe])
      (by first | exact hKC | exact hKC.le | linarith [hKC])
      (by first | exact hKX | exact hKX.le | linarith [hKX])
      (by first | exact hsa | exact hsa.le | linarith [hsa])
      (by first | exact hHh | exact hHh.le | linarith [hHh])
      (by first | exact hBd | exact hBd.le | linarith [hBd])
      (by first | exact hQg | exact hQg.le | linarith [hQg])
      (by first | exact hκg | exact hκg.le | linarith [hκg])
      (by first | exact hτg | exact hτg.le | linarith [hτg])
      (by first | exact hBd1 | exact hBd1.le | linarith [hBd1])
      (by first | exact hQ1 | exact hQ1.le | linarith [hQ1])
      (by first | exact hκ1 | exact hκ1.le | linarith [hκ1])
      (by first | exact hτ1 | exact hτ1.le | linarith [hτ1])
      (by first | exact hQ2 | exact hQ2.le | linarith [hQ2])
      (by first | exact hκ2 | exact hκ2.le | linarith [hκ2])
      (by first | exact hτ2 | exact hτ2.le | linarith [hτ2])
      (by first | exact hT | exact hT.le | linarith [hT])
      (by first | exact hAc | exact hAc.le | linarith [hAc])
      (by first | exact hKW | exact hKW.le | linarith [hKW])
      (by first | exact hcA | exact hcA.le | linarith [hcA])
      (by first | exact hKend | exact hKend.le | linarith [hKend])
      (by first | exact hLk | exact hLk.le | linarith [hLk])
      (by first | exact hμs | exact hμs.le | linarith [hμs])
      (by first | exact hκR | exact hκR.le | linarith [hκR])
      (by first | exact hκS | exact hκS.le | linarith [hκS])
      (by first | exact hcd | exact hcd.le | linarith [hcd]) (hT1.le.trans hT10.le)
      (by first | exact hQi | exact hQi.le | linarith [hQi])
      (by first | exact hκi | exact hκi.le | linarith [hκi])
      (by first | exact hτi | exact hτi.le | linarith [hτi])
      (by first | exact hBd' | exact hBd'.le | linarith [hBd'])
      (by first | exact hCl | exact hCl.le | linarith [hCl])
      (by first | exact hκ | exact hκ.le | linarith [hκ])
      (by first | exact hμ | exact hμ.le | linarith [hμ]) Fk (fun k => rfl) R1k (fun k i => rfl) eta1k (fun k i => rfl) qk (fun k i => rfl) lastk (fun k i => rfl)
      srck (fun k => rfl) η0S (fun k => rfl) endk (fun k => rfl) ηk (fun k => rfl)
  -- the constants of the bound
  have hq4 : 0 < 1-(1-ξ)^4 := by
    have h1 : 0 ≤ 1-ξ := by linarith
    have h2 : 1-ξ < 1 := by linarith
    have : (1-ξ)^4 < 1 := pow_lt_one₀ h1 h2 (by norm_num)
    linarith
  set Cs0 : ℝ := 2*(2*1*(ℓ1*(wS 2 (κR*κS*κR) μs 1*srcK1 ν C1)*13)) with hCs0d
  set Ce : ℝ := (Cs0*1*T0+1)/(1-(1-ξ)^4) with hCed
  set Nk : ℕ → ℕ := fun k => ⌊Bk k/(2*T0)⌋₊-2 with hNkd
  refine ⟨ξ,Ce,hξ,hξ1,fun k => ((1-ξ)^4)^(Nk k)*Ce+ηk k/(1-(1-ξ)^4),?_,?_⟩
  · have hT0p : 0 < T0 := hT1.trans hT10
    have h1ξ : 0 ≤ 1-ξ := by linarith
    have h1 := expSmall_geom_floor hn (ρ:=(1-ξ)^4) (T0:=T0) (Ce:=Ce) (pow_nonneg h1ξ 4) (by linarith [hq4]) hT0p
      (BS:=Bk) (Eventually.of_forall fun k => le_max_right _ _)
    have h2 := hηkE.const_mul hn (1/(1-(1-ξ)^4))
    exact (h1.add hn h2).mono (Eventually.of_forall fun k => le_of_eq (congrArg abs (by ring)))
  · -- the bound on each slab
    have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
    have e2 : ∀ᶠ k in atTop,(1:ℝ) ≤ cutDegree (nS k) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
    have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
    have e7 : ∀ᶠ k in atTop,4*T0 ≤ Bk k :=
      ((cutDegree_seq hn).eventually (eventually_ge_atTop (4*T0))).mono fun k h => h.trans (le_max_right _ _)
    have e8 : ∀ᶠ k in atTop,T ≤ Ustar (nS k) := (tendsto_Ustar hn).eventually (eventually_ge_atTop T)
    have e9 : ∀ᶠ k in atTop,T ≤ Tst (nS k) := by
      filter_upwards [(cutDegree_seq hn).eventually (eventually_ge_atTop T)] with k hk
      have h1 : (cutDegree (nS k):ℝ) ≤ (cutDegree (nS k):ℝ)*cutU (nS k)+1 := by
        have := cutU_nonneg (nS k); have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))
        by_cases h : (1:ℝ) ≤ cutDegree (nS k)
        · nlinarith [cutU_ge_one h]
        · push Not at h; nlinarith
      have h2 := Real.add_one_le_exp ((cutDegree (nS k):ℝ)*cutU (nS k))
      unfold Tst; linarith
    have e11 : ∀ᶠ k in atTop,|ηk k| ≤ 1 := by
      obtain ⟨c',hc',h⟩ := hηkE
      filter_upwards [h] with k hk
      refine hk.trans ?_
      unfold cutError; exact Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); nlinarith)
    filter_upwards [e1,e2,hb0ev,e4,hdat,hwev,e7,e8,e9,hYev,e11] with k h1 h2 hb0 h4 hd hw h7 h8 h9 hY h11
    intro G hG hG1
    have hn0 : 0 < nS k := h1
    have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
    have hnr0 : (0:ℝ) < nS k := by linarith
    have hB1 : 1 ≤ Bk k := one_le_testB _
    have hB0 : 0 < Bk k := by linarith
    have hb0S' : b0S k=b0k k := by simp only [b0S,b0k]; rw [if_pos hb0]
    obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
    obtain ⟨Sn,Ss,Sn',Ss',Sl,hSnc,hSsc,hW,hD,hA,hθ,hloc',htrig,hend⟩ := hw
    have hH : 0 ≤ Hk k := Real.rpow_nonneg (by linarith) _
    obtain ⟨hlevW,htopW⟩ := htrig (Tst (nS k)) h9 (Hk k) (a k) (τ k) (z k) happ hρ1 hρ2 hH hτ'
    -- the two decay windows
    have hTL0 : 0 ≤ TLk k := by simp only [TLk]; positivity
    have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
        (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
      intro u hu
      have := hdec (TLk k/nS k) (by positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
        (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
      exact this
    have decay1 : ∀ u ∈ Icc (0:ℝ) (nS k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
        (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ C1*(1+u)^(-((7:ℝ)/6)) := by
      intro u hu
      exact hdec 1 zero_le_one (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1 (by rw [one_mul]; exact hu.2)
    -- the insertion bound
    have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith)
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
      have hm0 : 0 ≤ max Cg 0 := le_max_right _ _
      calc Cg*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) ≤ max Cg 0*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0) hlogT
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0) hlogT
    have hp0 : 0 ≤ pk k := (Real.exp_pos _).le
    -- the cutoff
    have hX : ∀ u ∈ Icc 0 (Bk k),|testChi (Bk k) u| ≤ 1 := fun u _ => testChi_abs_le _ _
    have hX' : ∀ u ∈ Icc 0 (Bk k),|testChi' (Bk k) u| ≤ Xp k := fun u _ => testChi'_abs_le hB0 hDχ u
    have hχX : ∀ r ∈ Icc 0 (Bk k),testChi (Bk k) r^2 ≤ 1 := fun r _ => testChi_sq_le _ _
    have hχR : ∀ r,Bk k/2+T0-T0 < r → testChi (Bk k) r=0 := fun r hr => testChi_late hB0 (by linarith)
    have hL : 0 ≤ Xp k := div_nonneg hDχ0 hB0.le
    have hLip : ∀ r ∈ Icc 0 (Bk k),∀ u ∈ Icc 0 r,|testChi (Bk k) u-testChi (Bk k) r| ≤ Xp k*(r-u) :=
      fun r _ u hu => testChi_lip hB0 hDχ hu.2
    -- the slab scales
    have hUs : Ustar (nS k) ≤ nS k := Ustar_le_self hnr
    have hUB : Ustar (nS k) ≤ nS k*Bk k := hUs.trans (le_mul_of_one_le_right hnr0.le hB1)
    have hRd : 0 < Rdk k := Real.rpow_pos_of_pos hnr0 _
    have hCL : 0 < CLk k := Real.exp_pos _
    have hC1 : 0 < C1 := Real.exp_pos _
    have hrQ : 0 ≤ riseQ ν (CLk k) := by
      unfold riseQ
      have := (mixed_cost_pos (ν:=ν) hCL).le
      have h0 := physRowConst_nonneg ν
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) this))
    have hKr0 : 0 ≤ Kr0k k := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hKr : ∀ i' ≤ mk k,riseK (nS k) ν (εS k) (CLk k) (Bk k) i' ≤ Kr0k k := by
      intro i' hi'
      refine (riseK_le hn0 hrQ hB0.le (hnε1 k) i').trans ?_
      have hi'' : (i':ℝ) ≤ mk k := by exact_mod_cast hi'
      have : (2*(i':ℝ)+4) ≤ 2*(mk k:ℝ)+4 := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hTB : T0 ≤ Bk k := by linarith
    -- the weights at `b_0=nε^2`
    rw [hb0S'] at hθ hlevW htopW
    rw [hmcd] at hA hθ
    -- the level remainders
    set Rm : ∀ i : ℕ,Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4) → ℝ := fun i Z =>
      testRem ν i (nS k) (εS k) τw Kw δw Cf D0w (b0k k) κe KC KX sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T
        (∑ i,|a k i|) (Hk k) (Tst (nS k)) ‖Z‖
        ‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖
        ‖cSum (perGen ν (nS k) (MS k)) Z‖ with hRmd
    have hm4 : mk k+4 ≤ mStar (nS k) := mTest_le _
    have hlev : ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ i < mk k,∀ Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4),
        ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
        Rs ≤ b0k k*inner ℝ Z ((∫ s in (0)..T,retG (Ss t)
          (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ
          (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) i s) Z)+Er →
        -∑ h,wLeg (Sn t) h (Sn' t) Z+2*inner ℝ (prodOp (fun _ => Sn t) Z) ((nS k:ℝ) •
          cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z)+
          2*b0k k*inner ℝ (prodOp (fun _ => Sn t) Z) (grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k)
            (hs k)) (Hk k) (a k) (τ k) (z k) (2*i+4) Z)+2*Rise ≤
        -ξl*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn t) Z) Z+(Rm i Z+2*(Er+Esw)) :=
      fun t ht ht1 i hi Z => hlevW t ht ht1 i (by omega) Z
    have htop : ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*mk k+4),
        -∑ h,wLeg (Ss t) h (Ss' t) Z+2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) •
          cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z)+
          2*b0k k*inner ℝ (prodOp (fun _ => Ss t) Z) (grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k)
            (hs k)) (Hk k) (a k) (τ k) (z k) (2*mk k+4) Z) ≤
        -ξl*((2*mk k+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss t) Z) Z+Rm (mk k) Z :=
      fun t ht ht1 Z => htopW t ht ht1 (mk k) (by omega) Z
    -- the source and the sizes
    have hS0b : ‖(((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G‖ ≤
        S0bk k := by
      rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((riseL_le p (hε0 k) (hs k) 1 G).trans (by rw [hG1,mul_one])) (abs_nonneg _)
    have hY0 : 0 ≤ max (YS k) 0 := le_max_right _ _
    have hF0 : 0 ≤ Fk k := mul_nonneg (facW_pos _).le (mul_nonneg (by positivity) hY0)
    have hF : ∀ i ≤ mk k,facW i*∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 ‖G‖))
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) ‖G‖))
        (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l ≤ Fk k := by
      intro i hi
      rw [hG1]
      have hs1 : ∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
          (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l ≤ ((Pk k:ℝ)+1)*max (YS k) 0 := by
        calc _ ≤ ∑ l ∈ range (Pk k+1),max (YS k) 0 := sum_le_sum fun l hl =>
              (hY i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl))).2.trans (le_max_left _ _)
          _ = _ := by simp
      have hs0 : 0 ≤ ∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
          (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l :=
        sum_nonneg fun l hl => (hY i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl))).1
      calc _ ≤ facW (mk k)*∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
            (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
            (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
            (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l := mul_le_mul_of_nonneg_right (facW_mono hi) hs0
        _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (facW_pos _).le
    have hδn : (0:ℝ) < (nS k:ℝ)^(-(1/8:ℝ)) := Real.rpow_pos_of_pos hnr0 _
    have hRm : ∀ i ≤ mk k,∀ Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4),‖Z‖+Real.sqrt (nS k)*
        ‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖ ≤ Fk k →
        Rm i Z ≤ R1k k i := by
      intro i hi Z hZ
      have hsn : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 hnr0
      have hc0 := norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z)
      have hZn : ‖Z‖ ≤ Fk k := by have := mul_nonneg hsn.le hc0; linarith
      have hZc : ‖cSum (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ Z‖ ≤
          Fk k/Real.sqrt (nS k) := by
        rw [le_div_iff₀ hsn]; have := norm_nonneg Z; linarith
      have hCp := hcper (nS k) (MS k) hn0 (hε0 k) (hs k) Z hδn hZ
      exact testRem_mono ν i (nS k) p (hε0 k) hτw.le hKw hδw hCf hD0w (by positivity) hκe hKC hKX hsa hHh hBd hQg
        hBd1 hQ1 hQ2 (by linarith) (sum_nonneg fun _ _ => abs_nonneg _) hH (by linarith) (norm_nonneg _) hZn
        hc0 hZc (norm_nonneg _) hCp
    -- the errors are below `η_0`
    have hm0 : ∀ x : ℝ,0 ≤ max x 0 := fun x => le_max_right _ _
    have hA1 : 0 ≤ ∑ i ∈ range (mk k),max (eta1k k i) 0 := sum_nonneg fun _ _ => hm0 _
    have hA2 : 0 ≤ ∑ i ∈ range (mk k+1),(max (R1k k i) 0+max (lastk k i) 0) :=
      sum_nonneg fun _ _ => add_nonneg (hm0 _) (hm0 _)
    have hη00 : 0 ≤ η0S k := by simp only [η0S]; linarith [hm0 (srck k)]
    have hle1 : ∀ i < mk k,eta1k k i ≤ η0S k := by
      intro i hi
      have h := single_le_sum (f:=fun i => max (eta1k k i) 0) (fun _ _ => hm0 _) (mem_range.2 hi)
      simp only [η0S]; linarith [le_max_left (eta1k k i) 0,hm0 (srck k)]
    have hle2 : ∀ i ≤ mk k,max (R1k k i) 0+max (lastk k i) 0 ≤ η0S k := by
      intro i hi
      have h := single_le_sum (f:=fun i => max (R1k k i) 0+max (lastk k i) 0) (fun _ _ => add_nonneg (hm0 _) (hm0 _))
        (mem_range.2 (Nat.lt_succ_of_le hi))
      simp only [η0S]; linarith [hm0 (srck k)]
    have hle3 : srck k ≤ η0S k := by
      simp only [η0S]; linarith [le_max_left (srck k) 0]
    have hTst0 : 0 ≤ Tst (nS k) := by linarith
    have key := test_energy3 p (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (Hk k) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi_hasDerivAt (Bk k)) (testChi'_cont (Bk k)) (testChi_zero (Bk k)) G hG (mk k) (Pk k)
      (b0:=b0k k) (C1:=C1) (N1:=nS k) (Tst1:=nS k) (C:=CLk k) (B:=Bk k) (R:=Bk k/2+T0) (p:=pk k) (Xχ:=1)
      (Xχ':=Xp k) (X:=1) (Lχ:=Xp k) (Tst:=TLk k) (Rd:=Rdk k) (F:=Fk k) (S0b:=S0bk k) (Tw:=Tst (nS k))
      (η0:=η0S k) (R1:=R1k k)
      rfl hH hτ' (scTest_nonneg _) hC1 hnr0.le hCL hp0 hpk hX hX' hχX hχR hL hLip le_rfl decayL le_rfl decay1
      hUB hUs hRd hCl hμ hκ (hloc (nS k) (MS k) (hε0 k) (hs k)) hμs hκR hκS hKW hLk hKr0 hKr hT1 hT10 hTB
      (by linarith [hB0]) hξ hξ1 hξL (by linarith) h8 hcA hκe hKend Ss Sn Ss' Sn' Sl Rm hSnc hSsc hW hD hA hθ
      hlev htop hloc' hq1 hq0 hq0' hend hS0b hF hRm
      (by intro i hi; rw [hG1]; exact hle1 i hi)
      (by have := hle2 (mk k) le_rfl; have := hm0 (lastk k (mk k)); linarith [le_max_left (R1k k (mk k)) 0])
      (by rw [hG1,srcK_one hG1,srcK_one hG1]; exact hle3) hη00
      hBd' hQi hκi hτi hTst0 hAc
      (fun R' j δ hδ Z F' hZ => hins (nS k) (MS k) (hε0 k) (hs k) hn0 hTst0 (a k) (τ k) (z k) happ hρ1 hρ2
        (hdT _ hTst0) hH hτ' R' j hδ Z hZ)
      (fun Z F' δ hδ hZ => hcper (nS k) (MS k) hn0 (hε0 k) (hs k) Z hδ hZ)
      (by
        intro i hi
        rw [hG1,srcK_one hG1,srcK_one hG1]
        have := hle2 i hi; have := hm0 (R1k k i)
        linarith [le_max_left (lastk k i) 0])
    dsimp only at key
    obtain ⟨kb,kd⟩ := key
    have hwS : 0 ≤ wS 2 (κR*κS*κR) μs 1 := by unfold wS; positivity
    have hsK : 0 ≤ srcK1 ν C1 := by
      unfold srcK1
      have := (mixed_cost_pos (ν:=ν) hC1).le; have := physRowConst_nonneg ν
      positivity
    have hb0k : |b0k k| ≤ ℓ1 := by
      rw [abs_of_nonneg (by simp only [b0k]; positivity)]; exact hnε1 k
    have hCs : 2*(2*‖G‖*(|b0k k| * (wS 2 (κR*κS*κR) μs 1*srcK ν C1 G)*13)) ≤ Cs0 := by
      rw [hG1,srcK_one hG1]
      have := mul_le_mul_of_nonneg_right hb0k (mul_nonneg hwS hsK)
      simp only [Cs0]; nlinarith
    have hT00 : 0 ≤ T0 := by linarith
    have hηk1 : ηk k ≤ 1 := (le_abs_self _).trans h11
    have hA0 : (2*(2*‖G‖*(|b0k k| * (wS 2 (κR*κS*κR) μs 1*srcK ν C1 G)*13)))*1*T0+ηk k ≤ Cs0*1*T0+1 := by
      have := mul_le_mul_of_nonneg_right hCs hT00
      nlinarith
    have hCe : ((2*(2*‖G‖*(|b0k k| * (wS 2 (κR*κS*κR) μs 1*srcK ν C1 G)*13)))*1*T0+ηk k)/(1-(1-ξ)^4) ≤ Ce :=
      div_le_div_of_nonneg_right hA0 hq4.le
    refine ⟨fun r hr => (kb r hr).trans hCe,?_⟩
    -- the last window
    have hT0 : 0 < T0 := by linarith
    have hx2 : (2:ℝ) ≤ Bk k/(2*T0) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hfl : 2 ≤ ⌊Bk k/(2*T0)⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
    have hNr : (Nk k:ℝ) ≤ Bk k/(2*T0)-2 := by
      simp only [Nk]; rw [Nat.cast_sub hfl]; push_cast
      linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ Bk k/(2*T0))]
    have hNT : (Nk k:ℝ)*T0 ≤ Bk k/2-2*T0 := by
      have := mul_le_mul_of_nonneg_right hNr hT00
      rw [sub_mul,div_mul_eq_mul_div,mul_comm 2 T0,← div_div,mul_div_assoc,div_self hT0.ne',mul_one] at this
      linarith
    have hξ0 : 0 ≤ 1-ξ := by linarith
    have hq0 : 0 ≤ ((1-ξ)^4)^(Nk k) := by positivity
    refine (kd (Nk k) (Bk k) le_rfl (by linarith)).trans ?_
    have := mul_le_mul_of_nonneg_left hCe hq0
    linarith

end
end SlabHeat3D
