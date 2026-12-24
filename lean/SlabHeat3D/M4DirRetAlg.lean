import SlabHeat3D.M4P1Cont

/-!
# M4: le:dir-return, the tensor bookkeeping

directional.tex, proof of le:dir-return: "Each one-leg comparison is made on `Y_h=S_{≠h}^{1/2}Z_i`, for
which `\frac12‖Y_h‖^2≤N^S_i≤\frac32‖Y_h‖^2` … errors paid in operator norm on the marked leg multiply
`‖Y_h‖^2` directly." With `W_h(X)=⟨S_{≠h}X_h⟩_Z` (`wLeg`), `‖Y_h‖^2=W_h(1)`:
`⟨𝒮Z,∑_hX_hZ⟩=∑_hW_h(SX)` (`inner_S_cSum`), `|W_h(X)|≤κW_h(1)` when `|⟨v,Xv⟩|≤κ|v|^2`
(`wLeg_abs_le`) and `W_h(1)≤2N^S` when `S≥\frac12` (`wLeg_one_le`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem inner_S_leg (S X : Matrix J J ℝ) (hS : Sᵀ=S) (h : Fin j) (Z : Ten J j) :
    inner ℝ (prodOp (fun _ => S) Z) (legOp X h Z)=wLeg S h (S*X) Z := by
  rw [inner_prodOp,real_inner_comm]
  simp only [hS]
  unfold wLeg
  have e1 := congrArg (fun F => F Z) (prodOp_legOp (fun _ => S) X h)
  have e2 := congrArg (fun F => F Z) (prodOp_legOp (update (fun _ => S) h 1) (S*X) h)
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  rw [e1,e2,update_idem,update_self,Matrix.one_mul]

/-- **`⟨𝒮Z,∑_hX_hZ⟩=∑_hW_h(SX)`.** -/
theorem inner_S_cSum (S X : Matrix J J ℝ) (hS : Sᵀ=S) (Z : Ten J j) :
    inner ℝ (prodOp (fun _ => S) Z) (cSum X Z)=∑ h,wLeg S h (S*X) Z := by
  unfold cSum
  rw [ContinuousLinearMap.sum_apply,inner_sum]
  exact sum_congr rfl fun h _ => inner_S_leg S X hS h Z

/-- A two-sided one-leg form bound lifts: `|W_h(X)|≤κW_h(1)`. -/
theorem wLeg_abs_le {S : Matrix J J ℝ} (hS : S.PosSemidef) (h : Fin j) {X : Matrix J J ℝ} {κ : ℝ}
    (hX : ∀ v : J → ℝ,|bil X v v| ≤ κ*∑ x,v x^2) (Z : Ten J j) :
    |wLeg S h X Z| ≤ κ*wLeg S h 1 Z := by
  have one : ∀ v : J → ℝ,bil (1 : Matrix J J ℝ) v v=∑ x,v x^2 := bil_one_sq
  have up := leg_lift (fun _ => S) (fun _ => hS) h X (κ • (1 : Matrix J J ℝ))
    (fun v => by rw [bil_smul,one]; exact (le_abs_self _).trans (hX v)) Z
  have lo := leg_lift (fun _ => S) (fun _ => hS) h ((-κ) • (1 : Matrix J J ℝ)) X
    (fun v => by rw [bil_smul,one]; have := neg_abs_le (bil X v v); have := hX v; linarith) Z
  have e1 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp (κ • (1 : Matrix J J ℝ)) h Z)) Z=κ*wLeg S h 1 Z :=
    wLeg_smul S h κ 1 Z
  have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp ((-κ) • (1 : Matrix J J ℝ)) h Z)) Z=(-κ)*wLeg S h 1 Z :=
    wLeg_smul S h (-κ) 1 Z
  have e3 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp X h Z)) Z=wLeg S h X Z := rfl
  rw [e1,e3] at up; rw [e2,e3] at lo
  rw [abs_le]; constructor <;> linarith

/-- **`W_h(1)≤2N^S`** when `S≥\frac12`. -/
theorem wLeg_one_le {S : Matrix J J ℝ} (hS : S.PosSemidef) (hS2 : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (h : Fin j) (Z : Ten J j) : wLeg S h 1 Z ≤ 2*inner ℝ (prodOp (fun _ => S) Z) Z := by
  have L := leg_lift (fun _ => S) (fun _ => hS) h ((1/2:ℝ) • (1 : Matrix J J ℝ)) S (fun v => by
    have := hS2.dotProduct_mulVec_nonneg v
    rw [bil_smul,bil_one_sq]
    have e : star v ⬝ᵥ ((S-(1/2:ℝ) • (1 : Matrix J J ℝ)) *ᵥ v)=bil S v v-(1/2)*∑ x,v x^2 := by
      have := bil_sub S ((1/2:ℝ) • (1 : Matrix J J ℝ)) v v
      rw [bil_smul,bil_one_sq] at this
      rw [← this]; simp only [bil,dotProduct,mulVec,star_trivial,mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
    linarith) Z
  have e1 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp ((1/2:ℝ) • (1 : Matrix J J ℝ)) h Z)) Z=(1/2)*wLeg S h 1 Z :=
    wLeg_smul S h (1/2) 1 Z
  have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp S h Z)) Z=inner ℝ (prodOp (fun _ => S) Z) Z := by
    have := congrArg (fun F => F Z) (prodOp_update_eq (fun _ => S) h S)
    simp only [ContinuousLinearMap.comp_apply,update_eq_self] at this
    rw [← this]
  rw [e1,e2] at L; linarith

end SlabHeat3D
