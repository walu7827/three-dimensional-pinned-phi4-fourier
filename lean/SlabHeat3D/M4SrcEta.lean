import SlabHeat3D.M4SrcSlabS
import SlabHeat3D.M4SrcNegl
import SlabHeat3D.M4TestRemNegl

/-!
# M4: the source work of the test, input `hη3` of `interval_energy`

`src_slab_S` bounds the weighted input work by `C_{src}χ(r)^2` plus a remainder and a weight switch.
On `r\in[0,B]` the remainder is at most `srcRemB` (`src_rem_le`), and the switch is
`4‖W-S_{loc}‖σ^3‖Z_0‖‖χS_0‖`; so `2⟨W^{\otimes}Z_0,χS_0⟩\le C_{src}χ^2+η_3` with an explicit `η_3`
(`src_eta`), which is negligible along the sequences (`negl_srcEta`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Filter Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The remainder of the source work along the test. -/
def srcEtaB (n : ℕ) (b0 G w K L Cχ B Sg δW σ F0 S0n : ℝ) : ℝ :=
  2*(srcRemB n b0 G w K L Cχ B Sg+4*δW*σ^3*F0*(facW 0*(Cχ*S0n)))

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

include hν hε hs in
/-- **The source work of the test**, input `hη3` of `interval_energy`. -/
theorem src_eta (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
    {C r B Lχ Cχ Tst : ℝ} (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc 0) (hc : 0<C) (hr : 0 ≤ r) (hrB : r ≤ B)
    (hTst : n*r+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ u ∈ Set.Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Set.Icc 0 B,|χ u| ≤ Cχ)
    {W Sl : Matrix J J ℝ} {σ μs κR κS δW F0 : ℝ} (hσ : 0 ≤ σ) (hW : ‖W‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS)
    (hδW : ‖W-Sl‖ ≤ δW)
    (hF0 : ‖facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r‖ ≤ F0) :
    2*inner ℝ (prodOp (fun _ => W) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r))
        (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))) ≤
      (2*(2*‖G‖*(abs b0*(wS σ (κR*κS*κR) μs 1*srcK ν C G)*13)))*χ r^2+
      srcEtaB n b0 ‖G‖ (wS σ (κR*κS*κR) μs 1) (srcK ν C G) Lχ Cχ B
        (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) δW σ F0 ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ := by
  have hCr : ∀ u ∈ Set.Icc 0 r,|χ u| ≤ Cχ := fun u hu => hCχ u ⟨hu.1,hu.2.trans hrB⟩
  have h := src_slab_S hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P hb0 hsc hc hr hTst decay hL hLip
    hCr hσ hW hSl hμs hκR hκS hΨ hΦ hSL
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hw0 : 0 ≤ wS σ (κR*κS*κR) μs 1 := by unfold wS; have := le_max_left 1 σ; positivity
  have hK0 : 0 ≤ srcK ν C G := by
    unfold srcK; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hSg : 0 ≤ ∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1) :=
    sum_nonneg fun m _ => pow_nonneg (by have := sum_nonneg fun ν' (_ : ν' ∈ univ) => abs_nonneg (a ν'); positivity) _
  have hR := src_rem_le (n:=n) (b0:=b0) (G:=‖G‖) (w:=wS σ (κR*κS*κR) μs 1) (K:=srcK ν C G) (L:=Lχ) (Cχ:=Cχ)
    (B:=B) (Sg:=∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) (r:=r) (χr:=χ r) hb00 (norm_nonneg _) hw0 hK0
    hL hSg hr hrB (hCχ r ⟨hr,hrB⟩)
  have hχS : ‖facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))‖ ≤ facW 0*(Cχ*‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖) := by
    have hf : 0 ≤ facW 0 := by unfold facW; exact Real.sqrt_nonneg _
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCχ r ⟨hr,hrB⟩) (norm_nonneg _))
      (Real.sqrt_nonneg _)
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
  have e : 2*abs (χ r)*‖G‖*(abs b0*(wS σ (κR*κS*κR) μs 1*srcK ν C G)*(13/12*(1+n*r)^((12:ℝ)/13))*
      (Lχ/n+∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))) =
      2*abs (χ r)*‖G‖*(abs b0*wS σ (κR*κS*κR) μs 1*srcK ν C G*(13/12*(1+n*r)^((12:ℝ)/13))*
      (Lχ/n+(∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1))*(Real.exp (b0*r)*Cχ*(b0/n)))) := by
    rw [sum_mul]; ring
  unfold srcEtaB
  rw [e] at h
  nlinarith

end

variable {nS : ℕ → ℕ}

/-- **The source remainder is negligible.** -/
theorem negl_srcEta (hn : Tendsto nS atTop atTop) {σ : ℝ}
    {b0S GS wS' KS LS CS BS SgS δS KδS FS S0S : ℕ → ℝ}
    (hB0 : ∀ k,0 ≤ BS k) (hb : Coarse nS b0S) (hG : Coarse nS GS) (hw : Coarse nS wS')
    (hK : Coarse nS KS) (hL : Coarse nS LS) (hC : Coarse nS CS) (hB : Coarse nS BS) (hSg : Coarse nS SgS)
    (he : Coarse nS (fun k => Real.exp (b0S k*BS k)))
    (hδ0 : ∀ k,0 ≤ δS k) (hδ : ∀ k,δS k ≤ KδS k/nS k) (hKδ : Coarse nS KδS)
    (hF : Coarse nS FS) (hS0 : Coarse nS S0S) :
    Negl nS (fun k => srcEtaB (nS k) (b0S k) (GS k) (wS' k) (KS k) (LS k) (CS k) (BS k) (SgS k) (δS k) σ (FS k)
      (S0S k)) := by
  have h1 := negl_srcRemB hn hB0 hb hG hw hK hL hC hB hSg he
  have hn1 : Negl nS (fun k => KδS k/nS k) :=
    ((negl_rpow (nS:=nS) 1 one_pos).mul_coarse hn hKδ).mono (by
      filter_upwards [npos_eventually hn] with k hk
      have : (0:ℝ) < nS k := by linarith
      rw [Real.rpow_neg_one,div_eq_mul_inv,mul_comm])
  have hδn : Negl nS δS := hn1.mono (Eventually.of_forall fun k => by
    rw [abs_of_nonneg (hδ0 k),abs_of_nonneg ((hδ0 k).trans (hδ k))]; exact hδ k)
  have h2 : Negl nS (fun k => 4*δS k*σ^3*FS k*(facW 0*(CS k*S0S k))) :=
    (hδn.mul_coarse hn ((((Coarse.const hn (4*σ^3)).mul hn hF).mul hn
      ((Coarse.const hn (facW 0)).mul hn (hC.mul hn hS0))))).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  exact ((Coarse.const hn 2).mul hn (Coarse.const hn 1) |> fun _ =>
    ((h1.add hn h2).mul_coarse hn (Coarse.const hn 2)).mono
      (Eventually.of_forall fun k => le_of_eq (by unfold srcEtaB; congr 1; ring)))

end
end SlabHeat3D
