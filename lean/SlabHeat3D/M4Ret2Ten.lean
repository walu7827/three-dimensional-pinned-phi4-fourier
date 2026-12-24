import SlabHeat3D.M4Ret2Read
import SlabHeat3D.M4DirTransTen
import SlabHeat3D.M4RetInsS

/-!
# M4, le:dir-return, second line: the leg vectors `Y_h=S_{≠h}^{1/2}Z`

directional.tex, proof of le:dir-return: "Each one-leg comparison is made on `Y_h=S_{≠h}^{1/2}Z_i`".
The weight `S` on the other legs and a kernel `K` on leg `h` act as
`prodOp(update S h K)=prodOp(update S h 1)∘K_h` (`prodOp_update_leg`), and for `S≥0` there is one
vector `Y_h` with `W_h(X)=⟨Y_h,X_hY_h⟩` for every `X` and `‖Y_h‖^2=W_h(1)` (`wLeg_factor`). The return
form is `⟨Z,G_tZ⟩=6∑_hW_h(K_t)` (`retG_inner`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_update_leg (S : Fin j → Matrix J J ℝ) (r : Fin j) (K : Matrix J J ℝ) :
    prodOp (update S r K)=(prodOp (update S r 1)).comp (legOp K r) := by
  rw [legOp_eq_prodOp,prodOp_comp]
  congr 1; funext h
  by_cases hh : h=r
  · subst hh; simp
  · simp [update_of_ne hh]

theorem wLeg_factor {S : Matrix J J ℝ} (hS : S.PosSemidef) (r : Fin j) (Z : Ten J j) :
    ∃ Y : Ten J j,(∀ W : Matrix J J ℝ,wLeg S r W Z=inner ℝ Y (legOp W r Y)) ∧ ‖Y‖^2=wLeg S r 1 Z := by
  obtain ⟨T,hT⟩ := psd_factor hS
  set T' := update (fun _ => T) r 1
  have hS' : update (fun _ => S) r 1=fun h => (T' h)ᵀ*T' h := by
    funext h
    by_cases hh : h=r
    · subst hh; simp [T']
    · simp only [T',update_of_ne hh]; exact hT
  have key : ∀ W : Matrix J J ℝ,wLeg S r W Z=inner ℝ (legOp W r (prodOp T' Z)) (prodOp T' Z) := by
    intro W
    unfold wLeg
    rw [hS',← prodOp_comp (fun h => (T' h)ᵀ) T',ContinuousLinearMap.comp_apply]
    have hc := congrArg (fun F => F Z) (prodOp_comm_leg T' r (by simp [T']) W)
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [inner_prodOp]
    simp only [transpose_transpose]
    rw [hc]
  refine ⟨prodOp T' Z,fun W => by rw [key,real_inner_comm],?_⟩
  rw [key,legOp_one,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1000000 in
theorem retG_inner {n M : ℕ} [NeZero M] (Sw Dt : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (Ur : Matrix (Site n M) (Site n M) ℝ) (i : ℕ) (t : ℝ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)) :
    inner ℝ (retG Sw Dt Ur i t Z) Z=6*∑ h,wLeg Sw h
      ((Matrix.of fun x y => newKer Ur⁻¹ (Sw*flowMat Dt t) x y : Matrix _ _ ℝ)*(flowMat Dt t)ᵀ) Z := by
  unfold retG wLeg
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,real_inner_smul_left,sum_inner]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [prodOp_update_leg,ContinuousLinearMap.comp_apply]

end SlabHeat3D
