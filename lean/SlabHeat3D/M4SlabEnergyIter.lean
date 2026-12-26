import SlabHeat3D.M4IntervalIter
import SlabHeat3D.M4IntervalEnergy

/-!
# M4: the energy of the summed test tensors over the whole slab

pr:dir-energy (technical.tex, "The final time value"): `interval_energy` on `[r_1-T_0,r_1]` for
`r_1\ge T_0` and on `[0,r_1]` for `r_1<T_0` (where the tensors vanish at `0`, `rec_slab_zero`) feeds
`interval_iter`. The endpoint switch terms `‖\mathcal S_n-\mathcal S_s‖σ^{j-1}‖Z‖^2` are bounded by
`κ_e` and a bound `F_i` of the weighted tensors. Result: `E\le(C_{src}XT_0+η)/(1-q)` on `[0,B]` and
the decay after the source stops (`slab_energy_iter`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The endpoint error of the slab energy: the energy constants and the switch terms. -/
def slabEndErr (m : ℕ) (A1 A0 Fz : ℕ → ℝ) (κe σ : ℝ) : ℝ :=
  2*∑ i ∈ range (m+1),(A1 i+A0 i+2*(((2*i+4:ℕ):ℝ)*κe*σ^(2*i+4-1)*Fz i^2))

set_option maxHeartbeats 4000000 in
/-- **The energy of the summed test tensors over the slab.** -/
theorem slab_energy_iter (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Ss Sn Ss' Sn' Sl : ℝ → Matrix J J ℝ) (Rm Rt : ℝ → ∀ i : ℕ,Ten J (2*i+4) → ℝ) (Ed : ℕ → ℕ → ℝ)
    {B R X T0 T1 ξ ξl σ c T T' θ κe Csrc η0 : ℝ} (hT1 : 0<T1) (hT10 : T1<T0) (hTB : T0 ≤ B) (hTR : T0 ≤ R)
    (hξ0 : 0 ≤ ξ) (hξp : 0 < ξ) (hξ1 : ξ < 1) (hξL : ξ ≤ ξl/2) (hb0 : 0 ≤ b0) (hT : 0 ≤ T) (hTT : T ≤ T')
    (hσ : 0 ≤ σ) (hσc : σ ≤ c) (hsc : ∀ i,0 ≤ sc i) (hCs : 0 ≤ Csrc) (hη0 : 0 ≤ η0)
    (hχX : ∀ r ∈ Icc 0 B,χ r^2 ≤ X) (hχR : ∀ r,R-T0 < r → χ r=0) (hχ0 : χ 0=0)
    (hSnc : Continuous Sn) (hSsc : Continuous Ss)
    (hW : ∀ t ∈ Set.Icc 0 T0,t ≠ T1 → (Sn t).PosSemidef ∧ (Ss t).PosSemidef ∧
      (Ss t-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef ∧ ‖Sn t‖ ≤ σ ∧ ‖Ss t‖ ≤ σ ∧ ‖Sl t‖ ≤ σ ∧ ‖Sn t-Ss t‖ ≤ κe)
    (hD : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → EDeriv Sn (Sn' t) t ∧ EDeriv Ss (Ss' t) t ∧ (Sn t)ᵀ=Sn t ∧ (Ss t)ᵀ=Ss t)
    (gA : ℝ → ℝ) (hgc : Continuous gA)
    (hA : ∀ t ∈ Set.Ioo 0 T0,∀ s ∈ Set.Icc T T',
      ‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl t*flowMat (D)ᵀ s) x y : Matrix J J ℝ)*(flowMat (D)ᵀ s)ᵀ‖ ≤ gA s ∧ gA s ≤ c)
    (hθ0 : 0 ≤ θ) (hθ : 12*b0*(∫ s in T..T',gA s) ≤ θ) (hθξ : 2*θ ≤ ξl/2)
    (hlev : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ i < m,∀ Z : Ten J (2*i+4),∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
      Rs ≤ b0*inner ℝ Z ((∫ s in (0)..T,retG (Ss t) (D)ᵀ U i s) Z)+Er →
      -∑ h,wLeg (Sn t) h (Sn' t) Z+2*inner ℝ (prodOp (fun _ => Sn t) Z) ((n:ℝ) • cSum (D)ᵀ Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn t) Z) (grP U H a τ z (2*i+4) Z)+2*Rise ≤
      -ξl*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn t) Z) Z+(Rm t i Z+2*(Er+Esw)))
    (htop : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ Z : Ten J (2*m+4),
      -∑ h,wLeg (Ss t) h (Ss' t) Z+2*inner ℝ (prodOp (fun _ => Ss t) Z) ((n:ℝ) • cSum (D)ᵀ Z)+
        2*b0*inner ℝ (prodOp (fun _ => Ss t) Z) (grP U H a τ z (2*m+4) Z) ≤
      -ξl*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss t) Z) Z+Rt t m Z)
    (hdesc : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss (r1-r)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ s in (0)..T',retG (Ss (r1-r)) (D)ᵀ U i s) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ Ed i l)
    (hη1 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i < m,
      Rm (r1-r) i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        winErr i (Sl (r1-r)) (Ss (r1-r)) ‖(U)⁻¹‖ σ c b0 T T' θ κe (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*(facW i*((∑ l ∈ range (P+1),Ed i l)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖)+
        (2*(i+1)+4:ℕ)*‖Sn (r1-r)-Ss (r1-r)‖*σ^(2*(i+1)+4-1)*‖(facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)‖*
          ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖) ≤ η0)
    (hη2 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → Rt (r1-r) m (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r) ≤ η0)
    (hη3 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 →
      2*inner ℝ (prodOp (fun _ => if 0 < m then Sn (r1-r) else Ss (r1-r)) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r))
        (facW 0 • (χ r • S0)) ≤ Csrc*χ r^2+η0)
    (hη4 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i ≤ m,
      |2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else Ss (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η0)
    {q1 q0 : ℝ} (hq1 : 1+ξ ≤ q1) (hq0 : 0 ≤ q0) (hq0' : q0 ≤ 1-ξ) {A1 A0 Fz : ℕ → ℝ}
    (hA1 : ∀ i,0 ≤ A1 i) (hA0 : ∀ i,0 ≤ A0 i)
    (hend1 : ∀ r1 ∈ Icc 0 B,∀ i ≤ m,q1^(2*i+4)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖^2-A1 i ≤
      inner ℝ (prodOp (fun _ => Ss 0) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1))
    (hend0 : ∀ r ∈ Icc 0 B,∀ i ≤ m,inner ℝ (prodOp (fun _ => Ss T0) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r) ≤
      q0^(2*i+4)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖^2+A0 i)
    (hFz : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖ ≤ Fz i) :
    let E := fun r => ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖^2
    let η := ((2*(m+1)+1)*η0)*T0+slabEndErr m A1 A0 Fz κe σ
    (∀ r ∈ Icc 0 B,E r ≤ (Csrc*X*T0+η)/(1-(1-ξ)^4)) ∧
    ∀ N : ℕ,∀ r ≤ B,R < r-N*T0 → E r ≤ ((1-ξ)^4)^N*((Csrc*X*T0+η)/(1-(1-ξ)^4))+η/(1-(1-ξ)^4) := by
  intro E η
  have hZ0 : ∀ i,slabSum hν hε hs b0 H sc a τ z χ S0 P i 0=0 := fun i => by
    unfold slabSum; simp [rec_slab_zero]
  have hE0 : E 0=0 := by simp [E,hZ0]
  have hEc : ContinuousOn E (Icc 0 T0) := (continuous_finset_sum _ fun i _ => continuous_const.mul
    ((continuous_const.smul (slabSum_cont hν hε hs b0 H sc a τ z hχ S0 P i)).norm.pow 2)).continuousOn
  have hK : 0 ≤ (2*((m:ℝ)+1)+1)*η0 := mul_nonneg (by positivity) hη0
  have hEnd0 : 0 ≤ slabEndErr m A1 A0 Fz κe σ := by
    unfold slabEndErr
    refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => ?_)
    have : 0 ≤ κe := (norm_nonneg _).trans (hW 0 ⟨le_rfl,(hT1.trans hT10).le⟩ hT1.ne).2.2.2.2.2.2
    have := hA1 i; have := hA0 i; have : 0 ≤ σ^(2*i+4-1) := pow_nonneg hσ _
    positivity
  have key : ∀ r1 ra,0 ≤ ra → r1-T0 ≤ ra → ra ≤ r1 → r1 ≤ B → ra ≠ r1-T1 → (ra=0 ∨ ra=r1-T0) →
      E r1 ≤ (1-ξ)^4*E ra+(∫ r in ra..r1,(Csrc*χ r^2+(2*(m+1)+1)*η0))+slabEndErr m A1 A0 Fz κe σ := by
    intro r1 ra h0 hra hrb hrB hrc hcase
    have hr1 : r1 ∈ Icc 0 B := ⟨h0.trans hrb,hrB⟩
    have hraB : ra ∈ Icc 0 B := ⟨h0,hrb.trans hrB⟩
    have h := interval_energy hν hε hs b0 H sc a τ z hχ S0 P m Ss Sn Ss' Sn' Sl Rm Rt Ed hT1 hT10 hra hrb hrc
      hξ0 hξ1 hξL hb0 hT hTT hσ hσc hsc (interval_hNc hν hε hs b0 H sc a τ z hχ S0 P m hSnc hSsc r1 _)
      hW hD gA hgc hA hθ0 hθ hθξ hlev htop
      (fun r hr hrc' => hdesc r1 hrB r (by linarith [hr.1]) (by linarith [hr.1]) hr.2 hrc')
      (fun r hr hrc' => hη1 r1 hrB r (by linarith [hr.1]) (by linarith [hr.1]) hr.2 hrc')
      (fun r hr hrc' => hη2 r1 hrB r (by linarith [hr.1]) (by linarith [hr.1]) hr.2 hrc')
      (fun r hr hrc' => hη3 r1 hrB r (by linarith [hr.1]) (by linarith [hr.1]) hr.2 hrc')
      (fun r hr hrc' => hη4 r1 hrB r (by linarith [hr.1]) (by linarith [hr.1]) hr.2 hrc')
      hq1 hq0 hq0' hA1 hA0 (fun i hi => by rw [sub_self]; exact hend1 r1 hr1 i hi)
      (fun i hi => by
        rcases hcase with e|e
        · subst e; simp [hZ0,hA0 i]
        · rw [show r1-ra=T0 by rw [e]; ring]; exact hend0 ra hraB i hi)
    refine h.trans (add_le_add_right ?_ _)
    unfold slabEndErr
    gcongr with i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have d1 := (hW 0 ⟨le_rfl,(hT1.trans hT10).le⟩ hT1.ne).2.2.2.2.2.2
    have d2 := (hW (r1-ra) ⟨by linarith,by linarith⟩ (fun e => hrc (by linarith))).2.2.2.2.2.2
    have z1 := hFz r1 hr1 i hi'
    have z2 := hFz ra hraB i hi'
    have hσp : 0 ≤ σ^(2*i+4-1) := pow_nonneg hσ _
    have c0 : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ) := Nat.cast_nonneg _
    have hκ0 : 0 ≤ κe := (norm_nonneg _).trans d1
    have hF0 : 0 ≤ Fz i := (norm_nonneg _).trans z1
    have hc3 : 0 ≤ ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+4-1) := mul_nonneg (mul_nonneg c0 hκ0) hσp
    have x1 : ((2*i+4:ℕ):ℝ)*‖Sn (r1-r1)-Ss (r1-r1)‖*σ^(2*i+4-1)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖ ≤
        ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+4-1)*Fz i^2 := by
      rw [sub_self,sq]
      have := norm_nonneg (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)
      have := mul_le_mul z1 z1 this (this.trans z1)
      have := mul_le_mul_of_nonneg_left d1 c0
      have k0 : 0 ≤ ‖Sn 0-Ss 0‖ := norm_nonneg _
      calc ((2*i+4:ℕ):ℝ)*‖Sn 0-Ss 0‖*σ^(2*i+4-1)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖
          = (((2*i+4:ℕ):ℝ)*‖Sn 0-Ss 0‖)*σ^(2*i+4-1)*(‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1)‖) := by ring
        _ ≤ (((2*i+4:ℕ):ℝ)*κe)*σ^(2*i+4-1)*(Fz i*Fz i) := by gcongr
        _ = _ := by ring
    have x2 : ((2*i+4:ℕ):ℝ)*‖Sn (r1-ra)-Ss (r1-ra)‖*σ^(2*i+4-1)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖ ≤
        ((2*i+4:ℕ):ℝ)*κe*σ^(2*i+4-1)*Fz i^2 := by
      rw [sq]
      have := norm_nonneg (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)
      have k0 : 0 ≤ ‖Sn (r1-ra)-Ss (r1-ra)‖ := norm_nonneg _
      calc ((2*i+4:ℕ):ℝ)*‖Sn (r1-ra)-Ss (r1-ra)‖*σ^(2*i+4-1)*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖
          = (((2*i+4:ℕ):ℝ)*‖Sn (r1-ra)-Ss (r1-ra)‖)*σ^(2*i+4-1)*(‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖*‖(facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)‖) := by ring
        _ ≤ (((2*i+4:ℕ):ℝ)*κe)*σ^(2*i+4-1)*(Fz i*Fz i) := by gcongr
        _ = _ := by ring
    linarith
  have hq1' : (1-ξ)^4 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by norm_num)
  have hX : 0 ≤ X := (sq_nonneg _).trans (hχX 0 ⟨le_rfl,hT1.le.trans (hT10.le.trans hTB)⟩)
  have it := interval_iter (E:=E) (χ2:=fun r => χ r^2) (K:=(2*((m:ℝ)+1)+1)*η0) (η1:=slabEndErr m A1 A0 Fz κe σ)
    (by positivity) hq1' hT1 hT10 hTB hTR hX hCs hK hEnd0 (hχ.pow 2) (fun r => sq_nonneg _) hχX
    (fun r h => by simp [hχR r h]) hE0 hEc
    (fun r1 h => key r1 (r1-T0) (by linarith [h.1]) le_rfl (by linarith) h.2 (fun e => by linarith) (Or.inr rfl))
    (fun r1 h h' => key r1 0 le_rfl (by linarith [h.2]) h.1 (by linarith [h.2]) (fun e => h' (by linarith))
      (Or.inl rfl))
  exact it

end
end SlabHeat3D
