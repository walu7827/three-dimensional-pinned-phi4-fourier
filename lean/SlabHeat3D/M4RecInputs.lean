import SlabHeat3D.M4RecF
import SlabHeat3D.M4RecDeriv

/-!
# M4: the size inputs of the weighted descent for the recursion

The hypotheses `hZs`, `hZd`, `hCd`, `hX` of `desc_slab_S`, for the tensors `Z_{i,l}` of the
recursion with a `C^1` profile `χ`, `χ(0)=0` (le:gr-coarse):
`‖Z_{i,l}‖\le B_{i,l}` (`rec_slab_coarse`); `‖Z(u)-Z(r)‖\le(r-u)B'_{i,l}`, `B'` the coarse bound for
`χ'`, since `Z'` is the recursion with source `χ'S` (`rec_slab_deriv`, `rec_slab_Zd`);
`‖𝖢Z‖\le F_{i,l}/\sqrt n` (`rec_slab_F`, `rec_slab_Cd`).
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- **The time increment of the recursion** (`hZd`). -/
theorem rec_slab_Zd (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (i l : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    ∀ u ∈ Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ'*‖S0‖)) i l := by
  intro u hu
  have hB' := rec_slab_coarse hν hε hs hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay i l
  have hd := fun x => rec_slab_deriv U U⁻¹ ε b0 H sc a τ z S0 hχ hχ' h0 i l x
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f:=recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l)
    (f':=fun x => recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 i l x) (C:=coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ'*‖S0‖)) i l)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hB' x ⟨hu.1.trans hx.1,hx.2.le.trans hr.2⟩) r ⟨hu.2,le_rfl⟩
  rw [norm_sub_rev] at this; linarith

/-- **The generator on the recursion is small** (`hCd`). -/
theorem rec_slab_Cd (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (i l : ℕ) :
    ∀ u ∈ Icc 0 R,‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ*‖S0‖)))
        (coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ'*‖S0‖))) sc b0 p Xχ ‖S0‖ i l/Real.sqrt n := by
  intro u hu
  have h := rec_slab_F hν hε hs hn b0 H sc a τ z hχ hχ' h0 S0 hs0 hc hR hb0 hp hX hX' hP decay i l u hu
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [le_div_iff₀ hsn]
  nlinarith [norm_nonneg (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)]

end
end SlabHeat3D
