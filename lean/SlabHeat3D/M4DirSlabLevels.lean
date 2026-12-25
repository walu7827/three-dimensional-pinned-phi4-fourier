import SlabHeat3D.M4DirLevelPt

/-!
# M4, pr:dir-energy: all levels of the slab energy at one time

The weights of `dir_interval_slab` are `\mathcal S_i=c_iW_n` below the top and `\mathcal S_m=c_mW_s` at the top,
with `c_i=(w_i^2)^{1/j_i}` (`facC`, so `c_i^{j_i}=w_i^2`). Here `W_n` is the weight with the correction
(`S_n=S_s+n^{-1}\mathrm{sym}K_c` of `level_slab`), `W_s` the weight of the returns. From the one-level
inequalities on `\hat Z_i` (`level_pt` below the top, `level_top_pt` at the top) we get the level
inequalities of `dir_interval_slab` for all `i\le m` at one time (`slab_levels_pt`). The rise into the top
level is read with `W_s` itself, so it costs no weight difference; below it the difference is `‖W_n-W_s‖`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- `c_i=(w_i^2)^{1/j_i}`, `j_i=2i+4`. -/
def facC (i : ℕ) : ℝ := (facW i^2)^(((2*i+4:ℕ):ℝ)⁻¹)

theorem facC_pow (i : ℕ) : facC i^(2*i+4)=facW i^2 :=
  Real.rpow_inv_natCast_pow (sq_nonneg _) (by omega)

theorem facC_pos (i : ℕ) : 0<facC i := Real.rpow_pos_of_pos (pow_pos (facW_pos i) 2) _

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **All levels at one time.** -/
theorem slab_levels_pt (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P m : ℕ) (r : ℝ) (Wn Wn' Ws Ws' : Matrix J J ℝ) {cw ξ η : ℝ}
    (Rem : ℕ → ℝ) (G : ∀ i : ℕ,Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)) (e : ℕ → ℕ → ℝ)
    (hsc : ∀ i,0 ≤ sc i) (hWn : Wn.PosSemidef) (hWs : Ws.PosSemidef) (hcw : 0 ≤ cw) (hn : ‖Wn‖ ≤ cw)
    (hsw : ‖Ws‖ ≤ cw)
    (hE : ∀ i < m,∀ l ∈ range (P+1),‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3)
        (prodOp (fun _ => Ws) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • G i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e i l)
    (hG : ∀ i < m,∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
      Rs ≤ b0*inner ℝ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (G i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+Er →
      -∑ h,wLeg Wn h Wn' (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*inner ℝ (prodOp (fun _ => Wn) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
        2*b0*inner ℝ (prodOp (fun _ => Wn) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+2*Rise ≤
      -ξ*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Wn) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+(Rem i+2*(Er+Esw)))
    (hT : -∑ h,wLeg Ws h Ws' (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)+
        2*inner ℝ (prodOp (fun _ => Ws) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
          ((n:ℝ) • cSum (D)ᵀ (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))+
        2*b0*inner ℝ (prodOp (fun _ => Ws) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
          (grP U H a τ z (2*m+4) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)) ≤
      -ξ*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ws) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
          (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)+Rem m)
    (hη : ∀ i < m,Rem i+2*(facW i*((∑ l ∈ range (P+1),e i l)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r‖)+
      (2*(i+1)+4:ℕ)*‖Wn-Ws‖*cw^(2*(i+1)+4-1)*‖facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r‖*
        ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖) ≤ η)
    (hηm : Rem m ≤ η) :
    ∀ i ≤ m,
      -∑ h,wLeg (facC i • if i < m then Wn else Ws) h (facC i • if i < m then Wn' else Ws')
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        (2*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn else Ws) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
          2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn else Ws) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+
        (ite (i < m) (2*inner ℝ (prodOp (fun _ => facC (i+1) • if i+1 < m then Wn else Ws)
            (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r))
          (slabRs U⁻¹ ε i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))) 0) ≤
        -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => facC i • if i < m then Wn else Ws)
            (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+η := by
  intro i hi
  by_cases him : i < m
  · simp only [if_pos him]
    have hWr : ‖(if i+1 < m then Wn else Ws)‖ ≤ cw := by split_ifs <;> assumption
    have hd : ‖(if i+1 < m then Wn else Ws)-Ws‖ ≤ ‖Wn-Ws‖ := by
      split_ifs
      · exact le_rfl
      · rw [sub_self,norm_zero]; exact norm_nonneg _
    refine level_pt hν hε hs b0 H sc a τ z χ S0 P i r Wn Wn' _ Ws (facC_pow i) (facC_pow (i+1)) (hsc i) hWn hcw hWr
      hsw (G i) (e i) (hE i him) (fun Rise Rs Er Esw h1 h2 => hG i him Rise Rs Er Esw h1 h2) (le_trans ?_ (hη i him))
    gcongr
  · have him' : i=m := by omega
    subst him'
    simp only [lt_irrefl]
    exact level_top_pt hν hε hs b0 H sc a τ z χ S0 P i r Ws Ws' (facC_pow i) (hsc i) hWs hT hηm

end
end SlabHeat3D
