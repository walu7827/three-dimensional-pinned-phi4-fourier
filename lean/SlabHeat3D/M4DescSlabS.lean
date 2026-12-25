import SlabHeat3D.M4WeightSwitch

/-!
# M4, le:dir-return, second line, for the slab weight

The descent errors of the slab weight `S_s` (`desc_slab_S`): `desc_rec_all_S` is applied to the local part
`S_{loc}`, whose physical coefficients decay by `phys_loc` (its rows `Ψ`, `Φ` and `S_{loc}` local), and
`desc_switch` pays for `S_s-S_{loc}`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The descent errors of the slab weight.** -/
theorem desc_slab_S (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0) (i l : ℕ)
    {τmax C r B T Zs Zd Cd C0 Ut R Cl κ μ T2 Tst : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (hb0 : b0=n*ε^2) (hsc : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r) (hrB : r ≤ B) (hT : 0 ≤ T)
    (hU : 0 ≤ Ut) (hR : 0<R)
    (hTst : n*r+(l:ℝ)*(H+τmax) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    {Ss Sl : Matrix J J ℝ} {σ μs κR κS : ℝ} (hσ : 0 ≤ σ) (hSs : ‖Ss‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hμs : 0<μs)
    (hκR : 0 ≤ κR) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hSL : CLoc Sl μs κS)
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤ Cd)
    (X Aa : ℕ → ℝ) (hX : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ X l')
    (hA : ∀ l',0 ≤ Aa l') (hT2 : n*r+(l:ℝ)*(H+τmax) ≤ T2)
    (hTw : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u) T2 (Aa l')) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ t in (0)..T,retG Ss (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      (newErrS n i b0 (sc (i+1)) r (min T (n*r)) Zs Zd Cd C0 g0 σ+
      abs b0*(wS σ (κR*κS*κR) μs (2*i+3)*oldB ν n (2*i+3) C R (min Ut (n*r)) Cl κ μ (X l) (Aa l) B)+
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS σ (κR*κS*κR) μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (X (l-(m+1))) (n*r) (Aa (l-(m+1))) B)+
      abs b0*‖(∫ t in (min T (n*r))..T,retG Sl (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖)+
      |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
        ((2*i+3+3:ℕ)*‖Ss-Sl‖*σ^(2*i+3+3-1)*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r‖))+
      |b0| *(T*retGK i ‖U⁻¹‖ σ ‖Ss-Sl‖)*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ := by
  refine (desc_switch hν hε hs i hT hσ hSs hSl _ _).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact desc_rec_all_S hν hε hs hn dd b0 H sc a τ z hχ S0 hS i l hH hτmax hτ hτ' hb0 hsc hc hr hrB hT hU hR hTst
    decay hCl hμ hκ hloc hσ hSl (by positivity) hμs
    (fun i q l => phys_loc U hμs.le hΨ hSL hΦ hκR hκS hκR i q l) g0 hg0c hg0 hC0 hZs hZd hZd0 hCd X Aa hX hA hT2 hTw

end
end SlabHeat3D
