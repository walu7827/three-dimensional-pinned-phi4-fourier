import SlabHeat3D.M4DirLevelScale
import SlabHeat3D.M4DirRiseW

/-!
# M4, pr:dir-energy: one level of the slab energy with its rise work

The hypothesis `hpt` of `dir_interval_slab` at a level `i` below the top, from the one-level inequality
of `level_slab` on the rescaled tensor `\hat Z_i=w_iZ_i` and the weighted rise work `rise_weighted`.

* `sumZ_hat`: the rescaled recursion of `rise_weighted` is `w_i` times the slab recursion `slabSum`.
* `rise_hat`: for the weight `c_{i+1}W` with `c_{i+1}^{j_{i+1}}=w_{i+1}^2` the rise term of `dir_interval_slab`
  is `⟨W^{\otimes}\hat Z_{i+1},\hat{\mathsf R}_i\hat Z_i⟩`.
* `level_pt`: if the rise is read with a weight `W_r` close to the weight `S_s` of the return
  (`|⟨W_r\hat Z_{i+1},\cdot⟩-⟨S_s\hat Z_{i+1},\cdot⟩|` by `pair_sub_weight`), and the one-level inequality holds for every
  rise readout `Rise` with `|Rise-Rs|\le E_{sw}`, `Rs\le b_0⟨\hat Z_i,G\hat Z_i⟩+E_r`, then the level-`i`
  inequality of `dir_interval_slab` holds for the weights `c_iW`, `c_{i+1}W_r`, with remainder
  `Rem+2(E_r+E_{sw})`, `E_r=w_i(\sum_le_l)‖\hat Z_i‖` the descent errors of `rise_weighted`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem sumZ_hat (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) :
    sumZ (E:=fun i => Ten J (2*i+4)) (fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1)
      (fun i => grP U H a τ z (2*i+4)) (fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) b0
      (fun r => facW 0 • (χ r • S0)) P i r=facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r := by
  rw [slabSum_eq]
  exact sumZ_scale (E:=fun i => Ten J (2*i+4)) (slabA U sc) (slabPc U H a τ z) (slabRs U⁻¹ ε) b0
    (fun r => χ r • S0) P facW (fun i => (facW_pos i).ne') i r

theorem rise_hat (i : ℕ) {c : ℝ} (hc : c^(2*(i+1)+4)=facW (i+1)^2) (W : Matrix J J ℝ)
    (Y : Ten J (2*(i+1)+4)) (X : Ten J (2*i+4)) :
    inner ℝ (prodOp (fun _ => c • W) Y) (slabRs U⁻¹ ε i X)=
      inner ℝ (prodOp (fun _ => W) (facW (i+1) • Y))
        (((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • X)) := by
  have hw := (facW_pos i).ne'
  rw [prodOp_const_smul,hc,ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,map_smul,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,slabRs]
  field_simp
  rfl

/-- **One level below the top, with its rise work.** -/
theorem level_pt (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) (W W' Wr Ws : Matrix J J ℝ) {ci ci1 cw ξ Rem η : ℝ}
    (hci : ci^(2*i+4)=facW i^2) (hci1 : ci1^(2*(i+1)+4)=facW (i+1)^2) (hsc : 0 ≤ sc i) (hW : W.PosSemidef)
    (hcw : 0 ≤ cw) (hWr : ‖Wr‖ ≤ cw) (hWs : ‖Ws‖ ≤ cw)
    (G : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)) (e : ℕ → ℝ)
    (hE : ∀ l ∈ range (P+1),‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ws) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • G (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e l)
    (hG : ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
      Rs ≤ b0*inner ℝ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (G (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+Er →
      -∑ h,wLeg W h W' (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+2*Rise ≤
      -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+(Rem+2*(Er+Esw)))
    (hη : Rem+2*(facW i*((∑ l ∈ range (P+1),e l)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r‖)+
      (2*(i+1)+4:ℕ)*‖Wr-Ws‖*cw^(2*(i+1)+4-1)*‖facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r‖*
        ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖) ≤ η) :
    -∑ h,wLeg (ci • W) h (ci • W') (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
      (2*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+
      2*inner ℝ (prodOp (fun _ => ci1 • Wr) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r))
          (slabRs U⁻¹ ε i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) ≤
      -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+η := by
  set Zh := facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r with hZh
  set Yh := facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r with hYh
  set Rh := (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))
  have hRW := rise_weighted hν hε hs Ws b0 H sc a τ z χ S0 P i r G e hE
  simp only [] at hRW
  rw [sumZ_hat hν hε hs,sumZ_hat hν hε hs] at hRW
  have hsub := pair_sub_weight hcw hWr hWs Yh (Rh Zh)
  have hL := hG (inner ℝ (prodOp (fun _ => Wr) Yh) (Rh Zh)) (inner ℝ (prodOp (fun _ => Ws) Yh) (Rh Zh))
    (facW i*((∑ l ∈ range (P+1),e l)*‖Zh‖))
    ((2*(i+1)+4:ℕ)*‖Wr-Ws‖*cw^(2*(i+1)+4-1)*‖Yh‖*‖Rh Zh‖) (by exact_mod_cast hsub) hRW
  have hR := rise_hat hν hε hs i hci1 Wr (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)
    (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
  rw [hR]
  have hsc' := level_scale (V0:=U) sc H b0 a τ z i W W' (slabSum hν hε hs b0 H sc a τ z χ S0 P i r) hci hsc hW hL
  linarith only [hsc',hη]

/-- **The top level.** There is no rise: the one-level inequality of `level_slab` at the last level, on
`\hat Z_m`, is the level-`m` inequality of `dir_interval_slab` for the weight `c_mS_s`. -/
theorem level_top_pt (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) (W W' : Matrix J J ℝ) {ci ξ Rem η : ℝ}
    (hci : ci^(2*i+4)=facW i^2) (hsc : 0 ≤ sc i) (hW : W.PosSemidef)
    (hG : -∑ h,wLeg W h W' (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) ≤
      -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+Rem) (hη : Rem ≤ η) :
    -∑ h,wLeg (ci • W) h (ci • W') (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
      (2*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+0 ≤
      -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => ci • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+η := by
  have hG' : -∑ h,wLeg W h W' (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+2*0 ≤
      -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => W) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+Rem := by linarith only [hG]
  have hsc' := level_scale (V0:=U) sc H b0 a τ z i W W' (slabSum hν hε hs b0 H sc a τ z χ S0 P i r) hci hsc hW hG'
  linarith only [hsc',hη]

end
end SlabHeat3D
