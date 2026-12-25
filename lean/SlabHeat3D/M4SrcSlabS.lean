import SlabHeat3D.M4DescSlabS
import SlabHeat3D.M4SrcWorkS

/-!
# M4, le:dir-return, the input work for the slab weight

The input work of the first level is read with the energy weight (`S_n` or `S_s`), which is not local in the
slab distance; `src_work_S` is applied to the local part `S_{loc}` and the change of weight costs
`4‖W-S_{loc}‖σ^3‖Z_0‖‖S_0‖` (`inner_prodOp_switch`, `src_slab_S`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- Changing the weight in a pairing. -/
theorem inner_prodOp_switch {j : ℕ} {W W' : Matrix J J ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hW : ‖W‖ ≤ σ) (hW' : ‖W'‖ ≤ σ)
    (Y X : Ten J j) :
    inner ℝ (prodOp (fun _ => W) Y) X ≤ inner ℝ (prodOp (fun _ => W') Y) X+j*‖W-W'‖*σ^(j-1)*‖Y‖*‖X‖ := by
  have h := prodOp_sub_norm (fun _ => W) (fun _ => W') hσ (fun _ => hW) (fun _ => hW') Y
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have e : inner ℝ (prodOp (fun _ => W) Y) X=inner ℝ (prodOp (fun _ => W') Y) X+
      inner ℝ (prodOp (fun _ => W) Y-prodOp (fun _ => W') Y) X := by rw [inner_sub_left]; ring
  rw [e]
  refine add_le_add le_rfl ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The input work with the energy weight.** -/
theorem src_slab_S (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
    {C r Lχ Cχ Tst : ℝ} (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc 0) (hc : 0<C) (hr : 0 ≤ r)
    (hTst : n*r+(P:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hL : 0 ≤ Lχ) (hLip : ∀ u ∈ Set.Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) (hCχ : ∀ u ∈ Set.Icc 0 r,|χ u| ≤ Cχ)
    {W Sl : Matrix J J ℝ} {σ μs κR κS : ℝ} (hσ : 0 ≤ σ) (hW : ‖W‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS) :
    inner ℝ (prodOp (fun _ => W) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r))
        (facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))) ≤
      (2*‖G‖*(abs b0*(wS σ (κR*κS*κR) μs 1*srcK ν C G)*13)*χ r^2+
      2*abs (χ r)*‖G‖*(abs b0*(wS σ (κR*κS*κR) μs 1*srcK ν C G)*(13/12*(1+n*r)^((12:ℝ)/13))*
        (Lχ/n+∑ m ∈ range P,((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)*(Real.exp (b0*r)*Cχ*(b0/n))))))+
      (2*0+4:ℕ)*‖W-Sl‖*σ^(2*0+4-1)*‖facW 0 • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P 0 r‖*
        ‖facW 0 • (χ r • ((((n:ℝ)*ε) • riseL U⁻¹ 1) G))‖ := by
  refine (inner_prodOp_switch hσ hW hSl _ _).trans (add_le_add ?_ le_rfl)
  exact src_work_S hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P hb0 hsc hc hr hTst decay hL hLip hCχ
    hSl (by positivity) hμs (fun i q l => phys_loc U hμs.le hΨ hSL hΦ hκR hκS hκR i q l)

end
end SlabHeat3D
