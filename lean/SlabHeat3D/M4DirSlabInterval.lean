import SlabHeat3D.M4DirSlabLevels
import SlabHeat3D.M4SrcWorkS

/-!
# M4, pr:dir-energy: one interval of the slab energy with the level weights

`dir_interval_slab` for the weights `\mathcal S_i(t)=c_iW_n(t)` below the top and `c_mW_s(t)` at the top
(`facC`), read at remaining time `t=r_1-r`. The level inequalities are those of `slab_levels_pt`; the
input work of the first level is read on the rescaled tensors (`src_scale`), where `src_work_S` bounds it;
the weight derivatives are those of `W_n,W_s` times `c_i`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem src_scale {c w : ℝ} (hcw : c^j=w^2) (W : Matrix J J ℝ) (Z Y : Ten J j) :
    inner ℝ (prodOp (fun _ => c • W) Z) Y=inner ℝ (prodOp (fun _ => W) (w • Z)) (w • Y) := by
  rw [prodOp_const_smul,hcw,ContinuousLinearMap.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right]
  ring
end

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **One interval of the slab energy with the level weights.** -/
theorem slab_interval (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Wn Ws : ℝ → Matrix J J ℝ) (Wn' Ws' : ℝ → Matrix J J ℝ) (r1 : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    {ra rb rc : ℝ} (hab : ra ≤ rb) (cS η : ℝ → ℝ) (hcS : Continuous cS) (hη : Continuous η)
    (hNc : ∀ i ∈ range (m+1),ContinuousOn (fun r => inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (Set.Icc ra rb))
    (hPS : ∀ r ∈ Set.Ioo ra rb,r ≠ rc → (Wn (r1-r)).PosSemidef ∧ (Ws (r1-r)).PosSemidef)
    (hpt : ∀ r ∈ Set.Ioo ra rb,r ≠ rc →
      EDeriv Wn (Wn' r) (r1-r) ∧ EDeriv Ws (Ws' r) (r1-r) ∧ (Wn (r1-r))ᵀ=Wn (r1-r) ∧ (Ws (r1-r))ᵀ=Ws (r1-r) ∧
      (∀ i ≤ m,
        -∑ h,wLeg (facC i • if i < m then Wn (r1-r) else Ws (r1-r)) h (facC i • if i < m then Wn' r else Ws' r)
            (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
          (2*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
              (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
            2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
              (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+
          (ite (i < m) (2*inner ℝ (prodOp (fun _ => facC (i+1) • if i+1 < m then Wn (r1-r) else Ws (r1-r))
              (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r))
            (slabRs U⁻¹ ε i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))) 0) ≤
          -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r))
              (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+η r) ∧
      2*inner ℝ (prodOp (fun _ => if 0 < m then Wn (r1-r) else Ws (r1-r)) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r))
        (facW 0 • (χ r • S0)) ≤ cS r+η r ∧
      ∀ i ≤ m,|2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-r) else Ws (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η r)
    {z1 z0 e : ℕ → ℝ} (hz0 : ∀ i ∈ range (m+1),0 ≤ z0 i)
    (h1 : ∀ i ∈ range (m+1),(1+ξ)^(2*i+4)*z1 i-e i ≤ inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-rb) else Ws (r1-rb))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i rb)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i rb))
    (h0 : ∀ i ∈ range (m+1),inner ℝ (prodOp (fun _ => facC i • if i < m then Wn (r1-ra) else Ws (r1-ra))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i ra) ≤
        (1-ξ)^(2*i+4)*z0 i+e i) :
    ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*z1 i ≤ (1-ξ)^4*∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*z0 i+
      (∫ r in ra..rb,(cS r+(2*(m+1)+1)*η r))+2*∑ i ∈ range (m+1),e i := by
  refine dir_interval_slab hν hε hs b0 H sc a τ z hχ S0 P m (fun i t => facC i • if i < m then Wn t else Ws t)
    (fun i r => facC i • if i < m then Wn' r else Ws' r) r1 hξ0 hξ1 (rc:=rc) hab cS η hcS hη hNc ?_ ?_ hz0 h1 h0
  · intro i _ r hr hrc
    refine prodOp_psd (fun _ => ?_) _
    refine PosSemidef.smul ?_ (facC_pos i).le
    split_ifs
    · exact (hPS r hr hrc).1
    · exact (hPS r hr hrc).2
  · intro r hr hrc
    obtain ⟨hEn,hEs,hSn,hSs,hlev,hsrc,hlast⟩ := hpt r hr hrc
    refine ⟨fun i => ?_,fun i => ?_,hlev,?_,hlast⟩
    · by_cases hi : i < m
      · simp only [hi,if_true]; exact ed_smul _ hEn
      · simp only [hi,if_false]; exact ed_smul _ hEs
    · simp only [transpose_smul]
      split_ifs
      · rw [hSn]
      · rw [hSs]
    · rw [src_scale (facC_pow 0)]; exact hsrc

end
end SlabHeat3D
