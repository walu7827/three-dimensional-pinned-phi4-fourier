import SlabHeat3D.M4RecInputs
import SlabHeat3D.M4RecCoarse0

/-!
# M4: the coarse inputs of the recursion with any level-zero bound

`rec_slab_F`, `rec_slab_Zd`, `rec_slab_Cd` with the level-zero bounds `X_0`, `X_0'` of `Z_{0,0}` (for `χ`)
and of its time derivative (for `χ'`) in place of `R X_χ‖S_0‖`, `R X_χ'‖S_0‖` (`rec_slab_coarse0`);
for the test both are given by `rec00_rise`.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

theorem rec_slab_F0 (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (h00 : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') :
    ∀ i l,∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) X0)
        (coarseB (riseK n ν ε C R) (b0*p*R) X0') sc b0 p Xχ ‖S0‖ i l := by
  intro i l r hr
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  have hB := rec_slab_coarse0 hν hε hs hn b0 H sc a τ z hχc S0 hs0 hc hR hb0 hp hX hP decay hX0 h00
  have hB' := rec_slab_coarse0 hν hε hs hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay hX0' h00'
  have hCl := rec_slab_C_le U U⁻¹ ε b0 H sc a τ z S0 hχ hχ' h0 (hX r hr) hb0 hP
    (ρ:=fun i => raiseCost ν (2*i+3)) (fun i x => riseL_le hν hε hs (2*i+3) x)
    (fun i l => hB i l r hr) (fun i l => hB' i l r hr) (fun i => Real.sqrt_nonneg _) hp i l
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have e : Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖=
      (n:ℝ)*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖/Real.sqrt n := by
    rw [eq_div_iff hsn.ne',mul_comm (Real.sqrt n),mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
  rw [e]
  unfold recF
  have h2 := div_le_div_of_nonneg_right hCl hsn.le
  have h1 := hB i l r hr
  have : (i-1)*2+3=2*(i-1)+3 := by ring
  simp only [this] at h2
  linarith

theorem rec_slab_Zd0 (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') (i l : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    ∀ u ∈ Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
      (r-u)*coarseB (riseK n ν ε C R) (b0*p*R) X0' i l := by
  intro u hu
  have hB' := rec_slab_coarse0 hν hε hs hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay hX0' h00' i l
  have hd := fun x => rec_slab_deriv U U⁻¹ ε b0 H sc a τ z S0 hχ hχ' h0 i l x
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f:=recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l)
    (f':=fun x => recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 i l x) (C:=coarseB (riseK n ν ε C R) (b0*p*R) X0' i l)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hB' x ⟨hu.1.trans hx.1,hx.2.le.trans hr.2⟩) r ⟨hu.2,le_rfl⟩
  rw [norm_sub_rev] at this; linarith

theorem rec_slab_Cd0 (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (h00 : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r‖ ≤ X0) {X0' : ℝ} (hX0' : 0 ≤ X0')
    (h00' : ∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ' S0 0 0 r‖ ≤ X0') (i l : ℕ) :
    ∀ u ∈ Icc 0 R,‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) X0)
        (coarseB (riseK n ν ε C R) (b0*p*R) X0') sc b0 p Xχ ‖S0‖ i l/Real.sqrt n := by
  intro u hu
  have h := rec_slab_F0 hν hε hs hn b0 H sc a τ z hχ hχ' h0 S0 hs0 hc hR hb0 hp hX hX' hP decay hX0 h00 hX0' h00' i l u hu
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [le_div_iff₀ hsn]
  nlinarith [norm_nonneg (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u)]

end
end SlabHeat3D
