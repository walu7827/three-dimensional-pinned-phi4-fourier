import SlabHeat3D.M4RecDeriv
import SlabHeat3D.M4RecNorm
import SlabHeat3D.M4WeakE
import SlabHeat3D.M4GrSumSlab

/-!
# M4: the coarse input for the tensors of the recursion

growing.tex, proof of le:gr-coarse: "Applying `𝖢_j` and dividing the recursion by `n` gives the
bound on `√n‖𝖢_jZ‖`, with the time derivative falling on `χ`."

`rec_slab_F`: with `χ(0)=0`, `‖Z_{i,l}(r)‖+√n‖𝖢Z_{i,l}(r)‖≤F_{i,l}` on `[0,R]`, where
`F_{i,l}=B_{i,l}+(B'_{i,l}+|s_i|B_{i,l}+|nε|ρ_{i-1}B_{i-1,l}+b_0pB_{i,l-1})/√n`, `B`, `B'` the
bounds `rec_slab_coarse` for `χ`, `χ'`, and `ρ_i` the rise cost of `slab_raise_le`.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The coarse input bound of `rec_slab_F`. -/
def recF (n : ℕ) (ν ε : ℝ) (Bc Bc' : ℕ → ℕ → ℝ) (sc : ℕ → ℝ) (b0 p Xχ S0n : ℝ) (i l : ℕ) : ℝ :=
  Bc i l+(Bc' i l+abs (sc i)*Bc i l+(if i=0 then (if l=0 then Xχ*S0n else 0) else
    abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l))+(if l=0 then 0 else b0*(p*Bc i (l-1))))/Real.sqrt n

theorem riseL_le (d : ℕ) (x : Ten (SlabCoord (Site n M)) (d+1)) :
    ‖riseL (U)⁻¹ d x‖ ≤ raiseCost ν d*‖x‖ :=
  slab_raise_le hν hε hs (WithLp.ofLp x)

/-- **le:gr-coarse, the bound on `√n‖𝖢_jZ‖`** for the tensors of the recursion. -/
theorem rec_slab_F (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχ : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (h0 : χ 0=0)
    (S0 : Ten (SlabCoord (Site n M)) 4)
    {C R p Xχ Xχ' : ℝ} (hs0 : ∀ i,0 ≤ sc i) (hc : 0<C) (hR : 0 ≤ R) (hb0 : 0 ≤ b0) (hp : 0 ≤ p)
    (hX : ∀ u ∈ Icc 0 R,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 R,|χ' u| ≤ Xχ')
    (hP : ∀ i v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*R),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) :
    ∀ i l,∀ r ∈ Icc 0 R,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      recF n ν ε (coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ*‖S0‖)))
        (coarseB (riseK n ν ε C R) (b0*p*R) (R*(Xχ'*‖S0‖))) sc b0 p Xχ ‖S0‖ i l := by
  intro i l r hr
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχ r).continuousAt
  have hB := rec_slab_coarse hν hε hs hn b0 H sc a τ z hχc S0 hs0 hc hR hb0 hp hX hP decay
  have hB' := rec_slab_coarse hν hε hs hn b0 H sc a τ z hχ' S0 hs0 hc hR hb0 hp hX' hP decay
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

/-- **The coarse input for the summed rescaled tensors** `w_iZ_i`. -/
theorem scSum_F {b0 H : ℝ} {sc : ℕ → ℝ} {ι : Type*} [Fintype ι] {a τ : ι → ℝ} {z : ι → ℤ × ℤ} {χ : ℝ → ℝ}
    {S0 : Ten (SlabCoord (Site n M)) 4} {P i : ℕ} {r : ℝ} {F : ℕ → ℝ}
    (hF : ∀ l,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ F l) :
    ‖scSum hν hε hs b0 H sc a τ z χ S0 P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (scSum hν hε hs b0 H sc a τ z χ S0 P i r)‖ ≤
      facW i*∑ l ∈ range (P+1),F l := by
  unfold scSum slabSum
  rw [map_smul,map_sum,norm_smul,norm_smul,Real.norm_of_nonneg (facW_pos i).le]
  have h1 := norm_sum_le (range (P+1)) fun l => recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r
  have h2 := norm_sum_le (range (P+1)) fun l =>
    cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
  have h3 : ∑ l ∈ range (P+1),(‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖) ≤
      ∑ l ∈ range (P+1),F l := sum_le_sum fun l _ => hF l
  rw [sum_add_distrib,← mul_sum] at h3
  have hw := (facW_pos i).le
  have hs0 := Real.sqrt_nonneg (n:ℝ)
  have := mul_le_mul_of_nonneg_left h2 hs0
  nlinarith

end

end SlabHeat3D
