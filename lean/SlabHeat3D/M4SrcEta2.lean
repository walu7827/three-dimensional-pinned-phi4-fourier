import SlabHeat3D.M4SrcTwoWin
import SlabHeat3D.M4SrcEta

/-!
# M4: the source work of the test with the decay cut at a fixed window

`src_eta` with `src_work_S2`: the constant in front of `χ(r)^2` is `srcK ν C_1 G`, the
fixed-window constant. Everything with the long-window constant `C` goes into the remainder:
`srcEtaB` as before (insertions after the first rise, the weight switch), and `srcTailB`, which
holds the Lipschitz part at `C_1` and the tail `13(C_χ+L_χB)(1+N_1)^{-1/13}` at `C`
(`src_eta2`). With `N_1=A_0n` the tail is negligible (`negl_srcTail`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Filter Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The part of the source work cut off by the fixed window. -/
def srcTailB (n : ℕ) (b0 G w K1 K L Cχ B N1 : ℝ) : ℝ :=
  2*srcRemB n b0 G w K1 L Cχ B 0+2*(2*Cχ*G*(abs b0*(w*K)*(13*(Cχ+L*B)*EulerSum.delay193 N1)))

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

include hν hε hs in
set_option maxHeartbeats 1000000 in
/-- **The source work of the test with the decay cut at `N_1`.** -/
theorem src_eta2 (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
    {C1 C N1 r B Lχ Cχ Tst1 Tst : ℝ} (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc 0) (hc1 : 0<C1) (hc : 0<C) (hN1 : 0 ≤ N1)
    (hr : 0 ≤ r) (hrB : r ≤ B) (hTst1 : N1 ≤ Tst1) (hTst : n*r+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay1 : ∀ u ∈ Set.Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ u ∈ Set.Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Set.Icc 0 B,|χ u| ≤ Cχ)
    {W Sl : Matrix J J ℝ} {σ μs κR κS δW F0 : ℝ} (hσ : 0 ≤ σ) (hW : ‖W‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS)
    (hδW : ‖W-Sl‖ ≤ δW)
    (hF0 : ‖facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r‖ ≤ F0) :
    2*inner ℝ (prodOp (fun _ => W) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r))
        (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))) ≤
      (2*(2*‖G‖*(abs b0*(wS σ (κR*κS*κR) μs 1*srcK ν C1 G)*13)))*χ r^2+
      (srcEtaB n b0 ‖G‖ (wS σ (κR*κS*κR) μs 1) (srcK ν C G) Lχ Cχ B
        (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) δW σ F0 ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖+
      srcTailB n b0 ‖G‖ (wS σ (κR*κS*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Cχ B N1) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hCr : ∀ u ∈ Set.Icc 0 r,|χ u| ≤ Cχ := fun u hu => hCχ u ⟨hu.1,hu.2.trans hrB⟩
  have hsw0 := inner_prodOp_switch hσ hW hSl
    (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r)
    (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G)))
  have hwk := src_work_S2 hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P hb0 hsc hc1 hc hN1 hr hTst1 hTst
    decay1 decay hL hLip hCr hSl (by positivity) hμs (fun i q l => phys_loc U hμs.le hΨ hSL hΦ hκR hκS hκR i q l)
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hw0 : 0 ≤ wS σ (κR*κS*κR) μs 1 := by unfold wS; have := le_max_left 1 σ; positivity
  have hK0 : 0 ≤ srcK ν C G := by
    unfold srcK; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hK10 : 0 ≤ srcK ν C1 G := by
    unfold srcK; have := (EulerSum.mixed_cost_pos (ν:=ν) hc1).le; positivity
  set w := wS σ (κR*κS*κR) μs 1
  set K := srcK ν C G
  set K1 := srcK ν C1 G
  set Sg := ∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)
  have hSg : 0 ≤ Sg :=
    sum_nonneg fun m _ => pow_nonneg (by have := sum_nonneg fun ν' (_ : ν' ∈ univ) => abs_nonneg (a ν'); positivity) _
  have hχr := hCχ r ⟨hr,hrB⟩
  have hC0 : 0 ≤ Cχ := (abs_nonneg _).trans hχr
  have hGn := norm_nonneg G
  have hχa := abs_nonneg (χ r)
  -- the three remainders of `src_work_S2`
  have R1 := src_rem_le (n:=n) (b0:=b0) (G:=‖G‖) (w:=w) (K:=K1) (L:=Lχ) (Cχ:=Cχ) (B:=B) (Sg:=0) (r:=r) (χr:=χ r)
    hb00 hGn hw0 hK10 hL le_rfl hr hrB hχr
  have R3 := src_rem_le (n:=n) (b0:=b0) (G:=‖G‖) (w:=w) (K:=K) (L:=Lχ) (Cχ:=Cχ) (B:=B) (Sg:=Sg) (r:=r) (χr:=χ r)
    hb00 hGn hw0 hK0 hL hSg hr hrB hχr
  have hpw : 0 ≤ (13/12:ℝ)*(1+n*r)^((12:ℝ)/13) := by positivity
  have hLn : 0 ≤ Lχ/n := div_nonneg hL hn'.le
  have hE0 : 0 ≤ Real.exp (b0*r)*Cχ*(b0/n) := by positivity
  have t1 : 2*abs (χ r)*‖G‖*(abs b0*(w*K1)*(13/12*(1+n*r)^((12:ℝ)/13))*(Lχ/n)) ≤
      srcRemB n b0 ‖G‖ w K1 Lχ Cχ B 0 := by
    refine le_trans (le_of_eq ?_) R1; ring
  have t3 : 2*abs (χ r)*‖G‖*(abs b0*(w*K)*(13/12*(1+n*r)^((12:ℝ)/13))*
      (∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))) ≤
      srcRemB n b0 ‖G‖ w K Lχ Cχ B Sg := by
    refine le_trans ?_ R3
    have e : ∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n)))=
        Sg*(Real.exp (b0*r)*Cχ*(b0/n)) := by simp only [Sg]; rw [sum_mul]
    rw [e]
    have hA : 0 ≤ 2*abs (χ r)*‖G‖*(abs b0*w*K*(13/12*(1+n*r)^((12:ℝ)/13))) := by positivity
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hLn : Sg*(Real.exp (b0*r)*Cχ*(b0/n)) ≤
      Lχ/n+Sg*(Real.exp (b0*r)*Cχ*(b0/n))) hA
    calc _ = 2*abs (χ r)*‖G‖*(abs b0*w*K*(13/12*(1+n*r)^((12:ℝ)/13)))*(Sg*(Real.exp (b0*r)*Cχ*(b0/n))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have t2 : 2*abs (χ r)*‖G‖*(abs b0*(w*K)*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1)) ≤
      2*Cχ*‖G‖*(abs b0*(w*K)*(13*(Cχ+Lχ*B)*EulerSum.delay193 N1)) := by
    have hd := (EulerSum.delay193_pos hN1).le
    have e : Lχ/n*(n*r)=Lχ*r := by field_simp
    rw [e]
    have h1 : abs (χ r)+Lχ*r ≤ Cχ+Lχ*B := add_le_add hχr (mul_le_mul_of_nonneg_left hrB hL)
    have h0 : 0 ≤ abs (χ r)+Lχ*r := add_nonneg hχa (mul_nonneg hL hr)
    have hk : 0 ≤ abs b0*(w*K) := mul_nonneg (abs_nonneg _) (mul_nonneg hw0 hK0)
    have q1 : 13*(abs (χ r)+Lχ*r)*EulerSum.delay193 N1 ≤ 13*(Cχ+Lχ*B)*EulerSum.delay193 N1 := by gcongr
    have q2 := mul_le_mul_of_nonneg_left q1 hk
    have q3 : 0 ≤ abs b0*(w*K)*(13*(abs (χ r)+Lχ*r)*EulerSum.delay193 N1) :=
      mul_nonneg hk (mul_nonneg (mul_nonneg (by norm_num) h0) hd)
    have q4 : 2*abs (χ r)*‖G‖ ≤ 2*Cχ*‖G‖ := mul_le_mul_of_nonneg_right (by linarith) hGn
    exact mul_le_mul q4 q2 q3 (by positivity)
  -- the weight switch
  have hχS : ‖facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))‖ ≤ facW 0*(Cχ*‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖) := by
    have hf : 0 ≤ facW 0 := by unfold facW; exact Real.sqrt_nonneg _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχr (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hsw : ((2*0+4:ℕ):ℝ)*‖W-Sl‖*σ^(2*0+4-1)*
      ‖facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r‖*
      ‖facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))‖ ≤
      4*δW*σ^3*F0*(facW 0*(Cχ*‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖)) := by
    have e4 : ((2*0+4:ℕ):ℝ)=4 := by norm_num
    have e3 : 2*0+4-1 = 3 := rfl
    rw [e4,e3]
    have hδ0 : 0 ≤ δW := (norm_nonneg _).trans hδW
    have hF00 : 0 ≤ F0 := (norm_nonneg _).trans hF0
    gcongr
  have ew : wS σ (κR*κS*κR) μs 1*srcK ν C1 G=w*K1 := rfl
  have ew' : wS σ (κR*κS*κR) μs 1*srcK ν C G=w*K := rfl
  rw [ew,ew'] at hwk
  unfold srcEtaB srcTailB
  have hR3 : srcRemB n b0 ‖G‖ w K Lχ Cχ B Sg ≥ 0 := (le_trans (by positivity) t3)
  have hsq : abs (χ r)^2=χ r^2 := sq_abs _
  linarith [hsw0,hwk,t1,t2,t3,hsw]

end

variable {nS : ℕ → ℕ}

/-- **The cut-off part of the source work is negligible** when `N_1\ge a n` with `a>0` fixed. -/
theorem negl_srcTail (hn : Tendsto nS atTop atTop) {a : ℝ} (ha : 0<a)
    {b0S GS wS' K1S KS LS CS BS N1S : ℕ → ℝ}
    (hB0 : ∀ k,0 ≤ BS k) (hb : Coarse nS b0S) (hG : Coarse nS GS) (hw : Coarse nS wS')
    (hK1 : Coarse nS K1S) (hK : Coarse nS KS) (hL : Coarse nS LS) (hC : Coarse nS CS) (hB : Coarse nS BS)
    (he : Coarse nS (fun k => Real.exp (b0S k*BS k))) (hN1 : ∀ k,a*nS k ≤ N1S k) :
    Negl nS (fun k => srcTailB (nS k) (b0S k) (GS k) (wS' k) (K1S k) (KS k) (LS k) (CS k) (BS k) (N1S k)) := by
  have h1 := negl_srcRemB hn hB0 hb hG hw hK1 hL hC hB (Coarse.const hn 0) he
  have hd : Negl nS (fun k => EulerSum.delay193 (N1S k)) := by
    refine ((negl_rpow (nS:=nS) ((1:ℝ)/13) (by norm_num)).mul_coarse hn
      (Coarse.const hn (a^(-((1:ℝ)/13))))).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have hk0 : (0:ℝ) < nS k := by linarith
    have hN : 0 ≤ N1S k := le_trans (by positivity) (hN1 k)
    have hd0 := (EulerSum.delay193_pos hN).le
    rw [abs_of_nonneg hd0]
    unfold EulerSum.delay193
    have h2 : a*nS k ≤ 1+N1S k := by linarith [hN1 k]
    have h3 : (1+N1S k)^(-((1:ℝ)/13)) ≤ (a*nS k)^(-((1:ℝ)/13)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
    rw [Real.mul_rpow ha.le hk0.le] at h3
    have h4 : 0 ≤ (nS k:ℝ)^(-((1:ℝ)/13))*a^(-((1:ℝ)/13)) := by positivity
    rw [abs_of_nonneg h4]
    linarith
  have hb' : Coarse nS (fun k => abs (b0S k)) := hb.mono (Eventually.of_forall fun k => by rw [abs_abs])
  have h2 : Negl nS (fun k => 2*(2*CS k*GS k*(abs (b0S k)*(wS' k*KS k)*(13*(CS k+LS k*BS k)*
      EulerSum.delay193 (N1S k))))) :=
    (hd.mul_coarse hn ((Coarse.const hn 2).mul hn ((((Coarse.const hn 2).mul hn hC).mul hn hG).mul hn
      ((hb'.mul hn (hw.mul hn hK)).mul hn ((Coarse.const hn 13).mul hn (hC.add hn (hL.mul hn hB))))))).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  exact ((h1.mul_coarse hn (Coarse.const hn 2)).add hn h2).mono
    (Eventually.of_forall fun k => le_of_eq (by unfold srcTailB; congr 1; ring))

end
end SlabHeat3D
