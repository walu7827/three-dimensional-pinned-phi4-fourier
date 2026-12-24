import SlabHeat3D.M4RetInsS
import SlabHeat3D.M4DescAll
import SlabHeat3D.M4PosLocalGen

/-!
# M4: le:dir-return, second line, at all times

`desc_rec_all` with the weight `S` on every output leg: for `r<T/n` the cut `min(T,nr)` is used
and the rest `∫_{min(T,nr)}^T G_S` is kept as an explicit term.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section gen
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem retG_cont (Sw Dt : Matrix J J ℝ) (Ur : Matrix I I ℝ) (i : ℕ) : Continuous (retG Sw Dt Ur i) := by
  have cΦ : ∀ a b,Continuous fun t => flowMat Dt t a b := flowMat_cont Dt
  have cΦS : ∀ a b,Continuous fun t => (Sw*flowMat Dt t) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun c _ => continuous_const.mul (cΦ c b)
  have cK : ∀ a b,Continuous fun t => (Matrix.of fun x y => newKer Ur⁻¹ (Sw*flowMat Dt t) x y : Matrix J J ℝ) a b :=
    fun a b => newKer_cont _ cΦS a b
  unfold retG
  refine continuous_const.smul (continuous_finset_sum _ fun h _ => prodOp_cont fun r a b => ?_)
  by_cases e : r=h
  · subst e
    simp only [update_self,Matrix.mul_apply,Matrix.transpose_apply]
    exact continuous_finset_sum _ fun c _ => (cK a c).mul (cΦ b c)
  · simp only [update_of_ne e]; exact continuous_const

end gen

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **le:dir-return, second line, at every `r≥0`** (`desc_rec_all` with the weight `S`). -/
theorem desc_rec_all_S (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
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
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hcS : 0 ≤ cS) (hSw : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖(Matrix.of fun x y => newKer U⁻¹ (Sw*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤ Cd)
    (X Aa : ℕ → ℝ) (hX : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u‖ ≤ X l')
    (hA : ∀ l',0 ≤ Aa l') (hT2 : n*r+(l:ℝ)*(H+τmax) ≤ T2)
    (hTw : ∀ l' ≤ l,∀ u ∈ Set.Icc 0 r,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l' u) T2 (Aa l')) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ t in (0)..T,retG Sw (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      newErrS n i b0 (sc (i+1)) r (min T (n*r)) Zs Zd Cd C0 g0 cS+
      abs b0*(wS cS Cs μs (2*i+3)*oldB ν n (2*i+3) C R (min Ut (n*r)) Cl κ μ (X l) (Aa l) B)+
      ∑ m ∈ range l,abs b0*Real.exp (b0*B)*
        (wS cS Cs μs (2*i+3)*insB ν n (2*i+3) (m+1) (∑ ν',|a ν'|) C (b0/n) (X (l-(m+1))) (n*r) (Aa (l-(m+1))) B)+
      abs b0*‖(∫ t in (min T (n*r))..T,retG Sw (D)ᵀ U i t) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ := by
  have hnr : 0 ≤ (n:ℝ)*r := mul_nonneg (Nat.cast_nonneg n) hr
  have h := desc_rec_S hν hε hs hn dd b0 H sc a τ z hχ S0 hS i l (C:=C) (r:=r) (B:=B) (T:=min T (n*r))
    (Zs:=Zs) (Zd:=Zd) (Cd:=Cd) (C0:=C0) (Ut:=min Ut (n*r)) (R:=R) (Cl:=Cl) (κ:=κ) (μ:=μ) (T2:=T2) (Tst:=Tst)
    hH hτmax hτ hτ' hb0 hsc hc hr hrB (le_min hT hnr) (min_le_right _ _) (le_min hU hnr) (min_le_right _ _) hR
    hTst decay hCl hμ hκ hloc hcS hSw hCs hμs hSloc g0 hg0c hg0 (fun t ht => hC0 t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
    hZs hZd hZd0 hCd X Aa hX hA hT2 hTw
  set W := recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r
  have hc : Continuous fun t => retG Sw (D)ᵀ U i t := retG_cont Sw (D)ᵀ U i
  have hint : ∀ a' b',IntervalIntegrable (fun t => retG Sw (D)ᵀ U i t) MeasureTheory.volume a' b' :=
    fun a' b' => hc.intervalIntegrable _ _
  have hsplit : (∫ t in (0)..T,retG Sw (D)ᵀ U i t)=
      (∫ t in (0)..min T (n*r),retG Sw (D)ᵀ U i t)+∫ t in (min T (n*r))..T,retG Sw (D)ᵀ U i t :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have e : ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
      b0 • (∫ t in (0)..T,retG Sw (D)ᵀ U i t) W=
      (((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ t in (0)..min T (n*r),retG Sw (D)ᵀ U i t) W)+
      b0 • (∫ t in (min T (n*r))..T,retG Sw (D)ᵀ U i t) W := by
    rw [hsplit,ContinuousLinearMap.add_apply,smul_add]; exact (add_assoc _ _ _).symm
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith

end

end SlabHeat3D
