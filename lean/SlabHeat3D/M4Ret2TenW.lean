import SlabHeat3D.M4Ret2Wt
import SlabHeat3D.M4DirTransTen

/-!
# M4, pr:dir-energy: the tensor step for the corrected weight

`tensor_absorb` with general two-sided bounds `lo·I≤S≤hi·I` (`tensor_absorbW`), and its use on the
weight `S+\frac1m\mathrm{sym}K` of `weight_corr` (`tensor_corr`): when `κ/m≤1/4` the bounds become
`1/4` and `7/4`, and the one-leg remainder gains `B^TK+KB-\frac1m\mathrm{sym}K'`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

section
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- **`tensor_absorb` with general bounds.** -/
theorem tensor_absorbW {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {t : ℝ} (hS : EDeriv S S' t)
    (hsym : (S t)ᵀ=S t) {lo hi : ℝ} (hlo0 : 0 ≤ lo)
    (hb : ∀ y,lo*bil (1 : Matrix J J ℝ) y y ≤ bil (S t) y y ∧ bil (S t) y y ≤ hi*bil (1 : Matrix J J ℝ) y y)
    (B R0 D G : Matrix J J ℝ) (hD : Dᵀ=D) (hG : G.PosSemidef) {a s c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hleg : ∀ y,bil (c • (Bᵀ*S t+S t*B)-S') y y ≤ bil (R0+a • (D*D)+s • 1-c • G) y y) (Z : Ten J j) :
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => S t) Z) Z) (∑ r,wLeg (S t) r S' Z) t ∧
    c*(inner ℝ (prodOp (fun _ => S t) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => S t) Z) (cSum B Z))-
      ∑ r,wLeg (S t) r S' Z ≤
      ∑ r,wLeg (S t) r R0 Z+a*hi^(j-1)*∑ r,‖legOp D r Z‖^2+s*hi^(j-1)*(j*‖Z‖^2)-
        c*∑ r,wLeg (S t) r G Z ∧
    lo^(j-1)*∑ r,inner ℝ (legOp G r Z) Z ≤ ∑ r,wLeg (S t) r G Z := by
  have hpos : ∀ y,0 ≤ bil (S t) y y := fun y =>
    le_trans (mul_nonneg hlo0 (bil_one_nonneg y)) (hb y).1
  obtain ⟨h1,h2⟩ := tensor_step hS hsym hpos B _ c hleg Z
  have hSp : (S t).PosSemidef := psd_of_bil hsym hpos
  have hup : (hi • (1 : Matrix J J ℝ)-S t).PosSemidef := by
    refine psd_of_bil (by rw [transpose_sub,transpose_smul,transpose_one,hsym]) fun y => ?_
    rw [bil_sub,bil_smul]; linarith [(hb y).2]
  have hlo : (S t-lo • (1 : Matrix J J ℝ)).PosSemidef := by
    refine psd_of_bil (by rw [transpose_sub,transpose_smul,transpose_one,hsym]) fun y => ?_
    rw [bil_sub,bil_smul]; linarith [(hb y).1]
  have cmp := fun (P : Matrix J J ℝ) (hP : P.PosSemidef) (r : Fin j) =>
    weight_compare hlo0 hSp hup hlo hP r Z
  refine ⟨h1,?_,?_⟩
  · refine h2.trans ?_
    have e : ∀ r,inner ℝ (prodOp (update (fun _ => S t) r 1) (legOp (R0+a • (D*D)+s • 1-c • G) r Z)) Z=
        wLeg (S t) r R0 Z+a*wLeg (S t) r (D*D) Z+s*wLeg (S t) r 1 Z-c*wLeg (S t) r G Z := fun r => by
      change wLeg (S t) r _ Z=_
      rw [wLeg_sub,wLeg_add,wLeg_add,wLeg_smul,wLeg_smul,wLeg_smul]
    simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    have fD : ∑ r,wLeg (S t) r (D*D) Z ≤ hi^(j-1)*∑ r,‖legOp D r Z‖^2 := by
      rw [mul_sum]; refine sum_le_sum fun r _ => ?_
      have := (cmp _ (psd_mulSelf hD) r).2
      rw [inner_legOp_sq hD] at this; exact this
    have f1 : ∑ r,wLeg (S t) r 1 Z ≤ hi^(j-1)*(j*‖Z‖^2) := by
      have : ∀ r : Fin j,wLeg (S t) r 1 Z ≤ hi^(j-1)*‖Z‖^2 := fun r => by
        have := (cmp _ PosSemidef.one r).2
        unfold wLeg; rw [legOp_one,ContinuousLinearMap.one_apply]
        rwa [legOp_one,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] at this
      calc _ ≤ ∑ _r : Fin j,hi^(j-1)*‖Z‖^2 := sum_le_sum fun r _ => this r
        _=_ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    have := mul_le_mul_of_nonneg_left fD ha
    have := mul_le_mul_of_nonneg_left f1 hs
    linarith
  · rw [mul_sum]; exact sum_le_sum fun r _ => (cmp G hG r).1

end

variable {n M : ℕ} [NeZero M] {j : ℕ}
local notation "J" => SlabCoord (Site n M)

/-- **The tensor step for the corrected weight** `S+\frac1m\mathrm{sym}K`. -/
theorem tensor_corr {S : ℝ → Matrix J J ℝ} {S' : Matrix J J ℝ} {K : ℝ → Matrix J J ℝ} {K' : Matrix J J ℝ}
    {t : ℝ} (hS : EDeriv S S' t) (hK : EDeriv K K' t) (hsym : (S t)ᵀ=S t)
    (hb : ∀ y,(1/2)*bil (1 : Matrix J J ℝ) y y ≤ bil (S t) y y ∧ bil (S t) y y ≤ (3/2)*bil (1 : Matrix J J ℝ) y y)
    {m κ : ℝ} (hm : 0 < m) (hκ : ∀ y,|bil (K t) y y| ≤ κ*∑ x,y x^2) (hκm : κ/m ≤ 1/4)
    (B R0 D G : Matrix J J ℝ) (hD : Dᵀ=D) (hG : G.PosSemidef) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hleg : ∀ y,bil (m • (Bᵀ*S t+S t*B)-S') y y ≤ bil (R0+a • (D*D)+s • 1-m • G) y y) (Z : Ten J j) :
    let Sn := S t+(1/m) • symP (K t)
    let Sn' := S'+(1/m) • symP K'
    HasDerivAt (fun t => inner ℝ (prodOp (fun _ => S t+(1/m) • symP (K t)) Z) Z) (∑ r,wLeg Sn r Sn' Z) t ∧
    m*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ r,wLeg Sn r Sn' Z ≤
      ∑ r,wLeg Sn r (R0+(Bᵀ*K t+K t*B)-(1/m) • symP K') Z+a*(7/4)^(j-1)*∑ r,‖legOp D r Z‖^2+
        s*(7/4)^(j-1)*(j*‖Z‖^2)-m*∑ r,wLeg Sn r G Z ∧
    (1/4)^(j-1)*∑ r,inner ℝ (legOp G r Z) Z ≤ ∑ r,wLeg Sn r G Z := by
  intro Sn Sn'
  obtain ⟨c1,c2,c3,c4⟩ := weight_corr hS hK hsym B _ hm hκ hleg
  have hb' : ∀ y,(1/4)*bil (1 : Matrix J J ℝ) y y ≤ bil Sn y y ∧ bil Sn y y ≤ (7/4)*bil (1 : Matrix J J ℝ) y y := by
    intro y
    have h1 : bil (1 : Matrix J J ℝ) y y=∑ x,y x^2 := by
      simp [bil,one_apply,sq]
    have hy : 0 ≤ ∑ x,y x^2 := sum_nonneg fun _ _ => sq_nonneg _
    have := abs_le.mp (c3 y)
    have hk : κ/m*∑ x,y x^2 ≤ 1/4*∑ x,y x^2 := mul_le_mul_of_nonneg_right hκm hy
    have := hb y
    rw [h1] at this ⊢
    change (1/4)*_ ≤ bil (S t+(1/m) • symP (K t)) y y ∧ bil (S t+(1/m) • symP (K t)) y y ≤ (7/4)*_
    constructor <;> linarith
  have hleg' : ∀ y,bil (m • (Bᵀ*Sn+Sn*B)-Sn') y y ≤
      bil ((R0+(Bᵀ*K t+K t*B)-(1/m) • symP K')+a • (D*D)+s • 1-m • G) y y := by
    intro y
    have := c4 y
    have e : (R0+(Bᵀ*K t+K t*B)-(1/m) • symP K')+a • (D*D)+s • 1-m • G=
        (R0+a • (D*D)+s • 1-m • G)+(Bᵀ*K t+K t*B)-(1/m) • symP K' := by abel
    rw [e,bil_sub,bil_add]; rw [bil_sub,bil_add] at this
    have h0 := hleg y
    linarith
  exact tensor_absorbW c2 c1 (by norm_num) hb' B _ D G hD hG ha hs hleg' Z

end SlabHeat3D
