import SlabHeat3D.M4DirSlabStep
import SlabHeat3D.M4LevelWindow

/-!
# M4, pr:dir-energy: the energy step over one weight interval, long return window

`slab_step` on `[r_1-T_0,r_1]` with the weights `W_n(r_1-r)=\mathcal S_n`, `W_s(r_1-r)=\mathcal S_s`, the
return `G=∫_0^{T'}G_{\mathcal S_s}` over the long window `T'` and a constant error `η_0`
(`interval_energy`). The level inequalities are those of `level_slab` (with `∫_0^T`, margin `ξ_l`),
passed to the long window by `level_window` (margin `ξ_l/2`); at the last level the margin is kept as
`ξ_l\ge ξ_l/2`. What is left as hypotheses are the bounds by `η_0` (descent, remainders, source work,
insertion of the shift) and the endpoint comparisons.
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

/-- The extra error of `level_window` on a tensor `Z`. -/
def winErr (i : ℕ) (Sl Ss : Matrix J J ℝ) (a σ c b0 T T' θ κe : ℝ) (Z : Ten J (2*i+4)) : ℝ :=
  2*(b0*((T'-T)*(6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-Ss‖*c^(2*i+4-1)*‖Z‖^2))+retGK i a σ ‖Ss-Sl‖*‖Z‖^2))+
    θ*((2*i+4:ℕ):ℝ)*((2*i+4:ℕ)*κe*σ^(2*i+4-1)*‖Z‖*‖Z‖))

set_option maxHeartbeats 1600000 in
/-- **The energy step over one weight interval, with the long return window.** -/
theorem interval_energy (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Ss Sn Ss' Sn' Sl : ℝ → Matrix J J ℝ) (Rm Rt : ℝ → ∀ i : ℕ,Ten J (2*i+4) → ℝ) (Ed : ℕ → ℕ → ℝ)
    {r1 T0 T1 ξ ξl σ c T T' θ κe Csrc η0 : ℝ} (hT1 : 0<T1) (hT10 : T1<T0)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hξL : ξ ≤ ξl/2) (hb0 : 0 ≤ b0) (hT : 0 ≤ T) (hTT : T ≤ T')
    (hσ : 0 ≤ σ) (hσc : σ ≤ c) (hsc : ∀ i,0 ≤ sc i)
    (hNc : ∀ i ∈ range (m+1),ContinuousOn (fun r => inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else
      Ss (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
      (Set.Icc (r1-T0) r1))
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
    (hdesc : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 → ∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss (r1-r)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ s in (0)..T',retG (Ss (r1-r)) (D)ᵀ U i s) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ Ed i l)
    (hη1 : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 → ∀ i < m,
      Rm (r1-r) i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        winErr i (Sl (r1-r)) (Ss (r1-r)) ‖(U)⁻¹‖ σ c b0 T T' θ κe (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*(facW i*((∑ l ∈ range (P+1),Ed i l)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r‖)+
        (2*(i+1)+4:ℕ)*‖Sn (r1-r)-Ss (r1-r)‖*σ^(2*(i+1)+4-1)*‖facW (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r‖*
          ‖((facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)‖) ≤ η0)
    (hη2 : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 → Rt (r1-r) m (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r) ≤ η0)
    (hη3 : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 →
      2*inner ℝ (prodOp (fun _ => if 0 < m then Sn (r1-r) else Ss (r1-r)) (facW 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r))
        (facW 0 • (χ r • S0)) ≤ Csrc*χ r^2+η0)
    (hη4 : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 → ∀ i ≤ m,
      |2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else Ss (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η0)
    {q1 q0 : ℝ} (hq1 : 1+ξ ≤ q1) (hq0 : 0 ≤ q0) (hq0' : q0 ≤ 1-ξ) {A1 A0 : ℕ → ℝ}
    (hA1 : ∀ i,0 ≤ A1 i) (hA0 : ∀ i,0 ≤ A0 i)
    (hend1 : ∀ i ≤ m,q1^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1‖^2-A1 i ≤
      inner ℝ (prodOp (fun _ => Ss (r1-r1)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1))
        (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1))
    (hend0 : ∀ i ≤ m,inner ℝ (prodOp (fun _ => Ss (r1-(r1-T0))) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)))
        (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)) ≤
      q0^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)‖^2+A0 i) :
    ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1‖^2 ≤
      (1-ξ)^4*∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)‖^2+
      (∫ r in (r1-T0)..r1,(Csrc*χ r^2+(2*(m+1)+1)*η0))+
      2*∑ i ∈ range (m+1),(A1 i+A0 i+
        ((2*i+4:ℕ)*‖Sn (r1-r1)-Ss (r1-r1)‖*σ^(2*i+4-1)*‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1‖*
          ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r1‖+
         (2*i+4:ℕ)*‖Sn (r1-(r1-T0))-Ss (r1-(r1-T0))‖*σ^(2*i+4-1)*
          ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)‖*
          ‖facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i (r1-T0)‖)) := by
  have hξl : 0 ≤ ξl := by linarith
  have ht : ∀ r ∈ Set.Icc (r1-T0) r1,r ≠ r1-T1 → r1-r ∈ Set.Icc 0 T0 ∧ r1-r ≠ T1 := fun r hr hrc =>
    ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,fun h => hrc (by linarith)⟩
  have ht' : ∀ r ∈ Set.Ioo (r1-T0) r1,r ≠ r1-T1 → r1-r ∈ Set.Ioo 0 T0 ∧ r1-r ≠ T1 := fun r hr hrc =>
    ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,fun h => hrc (by linarith)⟩
  refine slab_step hν hε hs b0 H sc a τ z hχ S0 P m Sn Ss (fun r => Sn' (r1-r)) (fun r => Ss' (r1-r))
    (fun r i => ∫ s in (0)..T',retG (Ss (r1-r)) (D)ᵀ U i s) (fun _ i l => Ed i l)
    (fun r i => if i < m then Rm (r1-r) i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        winErr i (Sl (r1-r)) (Ss (r1-r)) ‖(U)⁻¹‖ σ c b0 T T' θ κe (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
      else Rt (r1-r) i (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
    r1 hξ0 hξ1 hξL hσ (ra:=r1-T0) (rb:=r1) (rc:=r1-T1) (by linarith) (fun r => Csrc*χ r^2) (fun _ => η0)
    (by fun_prop) continuous_const hsc hNc (by intro h; linarith) (by intro h; linarith) ?_ ?_ hq1 hq0 hq0' hA1 hA0
    hend1 hend0
  · intro r hr hrc
    obtain ⟨h1,h2⟩ := ht r hr hrc
    obtain ⟨a1,a2,-,a4,a5,-,-⟩ := hW _ h1 h2
    exact ⟨a1,a2,a4,a5⟩
  · intro r hr hrc
    obtain ⟨h1,h2⟩ := ht' r hr hrc
    obtain ⟨d1,d2,d3,d4⟩ := hD _ h1 h2
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := hW _ (Set.Ioo_subset_Icc_self h1) h2
    refine ⟨d1,d2,d3,d4,fun i hi l hl => hdesc r hr hrc i hi l hl,?_,?_,?_,?_,hη3 r hr hrc,hη4 r hr hrc⟩
    · intro i hi Rise Rs Er Esw e1 e2
      simp only [if_pos hi]
      exact level_window hν hε hs i
        (LHS:=fun Rise => -∑ h,wLeg (Sn (r1-r)) h (Sn' (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
          2*inner ℝ (prodOp (fun _ => Sn (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            ((n:ℝ) • cSum (D)ᵀ (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
          2*b0*inner ℝ (prodOp (fun _ => Sn (r1-r)) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (grP U H a τ z (2*i+4) (facW i • slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+2*Rise)
        a2 a3 a1 hb0 hT hTT hσ hσc a5 a6 a4 a7 gA hgc (hA _ h1) hθ0 hθ hθξ _
        (hlev _ h1 h2 i hi _) Rise Rs Er Esw e1 e2
    · have hN := prodOp_psd (fun _ => a2) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)
      have hj : (0:ℝ) ≤ ((2*m+4:ℕ):ℝ) := Nat.cast_nonneg _
      have h := htop _ h1 h2 (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r)
      simp only [if_neg (lt_irrefl m)]
      have : -ξl*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss (r1-r)) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
          (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r) ≤
          -(ξl/2)*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss (r1-r)) (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r))
          (facW m • slabSum hν hε hs b0 H sc a τ z χ S0 P m r) := by
        have := mul_nonneg (mul_nonneg hξl hj) hN
        nlinarith
      linarith
    · intro i hi
      simp only [if_pos hi]
      exact hη1 r hr hrc i hi
    · simp only [if_neg (lt_irrefl m)]
      exact hη2 r hr hrc

end
end SlabHeat3D
