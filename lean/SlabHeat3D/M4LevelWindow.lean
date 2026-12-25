import SlabHeat3D.M4RiseTail
import SlabHeat3D.M4DirLevelK
import SlabHeat3D.M4DirTensorCmp

/-!
# M4, pr:dir-energy: the level inequality with the long return window

`level_slab` gives the one-level inequality with the return `b_0∫_0^TG_{S_s}` for a fixed large `T`.
The descent is paid against the long window `T'=U_*`. `level_window` passes from one to the other:
`ret_window` bounds the difference by `12b_0j(∫_T^{T'}g_A)⟨\mathcal S_sZ,Z⟩` plus switch errors, the
weight `\mathcal S_s` is compared with `\mathcal S_n` by `pair_sub_weight`, and with
`12b_0∫_T^{T'}g_A\le θ`, `2θ\le ξ/2` the tail fits in half the margin (`rise_window`).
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

/-- **The level inequality with the long return window.** -/
theorem level_window (i : ℕ) {LHS : ℝ → ℝ} {Ss Sl Sn : Matrix J J ℝ} (hS : Ss.PosSemidef)
    (hS2 : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (hSnp : Sn.PosSemidef) {σ c b0 T T' ξ Rm θ κe : ℝ}
    (hb0 : 0 ≤ b0) (hT : 0 ≤ T) (hTT : T ≤ T') (hσ : 0 ≤ σ) (hσc : σ ≤ c) (hSs : ‖Ss‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ)
    (hSn : ‖Sn‖ ≤ σ) (hd : ‖Sn-Ss‖ ≤ κe)
    (gA : ℝ → ℝ) (hgc : Continuous gA)
    (hA : ∀ t ∈ Set.Icc T T',‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)*
      (flowMat (D)ᵀ t)ᵀ‖ ≤ gA t ∧ gA t ≤ c)
    (hθ0 : 0 ≤ θ) (hθ : 12*b0*(∫ t in T..T',gA t) ≤ θ) (hθξ : 2*θ ≤ ξ/2) (Z : Ten J (2*i+4))
    (hlev : ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw → Rs ≤ b0*inner ℝ Z ((∫ t in (0)..T,retG Ss (D)ᵀ U i t) Z)+Er →
      LHS Rise ≤ -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn) Z) Z+(Rm+2*(Er+Esw))) :
    ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw → Rs ≤ b0*inner ℝ Z ((∫ t in (0)..T',retG Ss (D)ᵀ U i t) Z)+Er →
      LHS Rise ≤ -(ξ/2)*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn) Z) Z+
        ((Rm+2*(b0*((T'-T)*(6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-Ss‖*c^(2*i+4-1)*‖Z‖^2))+
          retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖*‖Z‖^2))+
          θ*((2*i+4:ℕ):ℝ)*((2*i+4:ℕ)*κe*σ^(2*i+4-1)*‖Z‖*‖Z‖)))+2*(Er+Esw)) := by
  have hj : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
  have hNs0 : 0 ≤ inner ℝ (prodOp (fun _ => Ss) Z) Z := prodOp_psd (fun _ => hS) Z
  have hw := ret_window hν hε hs i hS hS2 hb0 hT hTT hσ hσc hSs hSl gA hgc hA Z
  refine rise_window (Ns:=inner ℝ (prodOp (fun _ => Ss) Z) Z) hlev ?_ ?_ hθ0 hj (prodOp_psd (fun _ => hSnp) Z) hθξ
  · have : 12*b0*(2*i+4:ℕ)*(∫ t in T..T',gA t)*inner ℝ (prodOp (fun _ => Ss) Z) Z ≤
        θ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss) Z) Z := by
      have := mul_le_mul_of_nonneg_right hθ (mul_nonneg hj hNs0)
      nlinarith
    linarith
  · have h := pair_sub_weight hσ hSn hSs Z Z
    have h2 : ((2*i+4:ℕ):ℝ)*‖Sn-Ss‖*σ^(2*i+4-1)*‖Z‖*‖Z‖ ≤ ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+4-1)*‖Z‖*‖Z‖ := by
      have : 0 ≤ σ^(2*i+4-1)*‖Z‖*‖Z‖ := by positivity
      have := mul_le_mul_of_nonneg_left hd hj
      nlinarith
    have := (abs_le.1 h).1
    linarith

end
end SlabHeat3D
