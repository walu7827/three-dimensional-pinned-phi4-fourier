import SlabHeat3D.M4RetOne

/-!
# M4: le:dir-return, first line on the tensors

directional.tex, proof of le:dir-return: "Each one-leg comparison is made on `Y_h=S_{≠h}^{1/2}Z_i`".
A two-sided one-leg form bound `|⟨v,Xv⟩|≤⟨v,Yv⟩` lifts to `|W_h(X)|≤W_h(Y)` (`wLeg_abs_form`), and
`⟨𝒮Z,∑_hD_hZ⟩=∑_hW_h(SD)` turns the one-leg statement of `ret_one` into the first line with `D_T` in
place of `𝒫_j` (`ret_first_ten`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem wLeg_abs_form {S : Matrix J J ℝ} (hS : S.PosSemidef) (h : Fin j) {X Y : Matrix J J ℝ}
    (hXY : ∀ v : J → ℝ,|bil X v v| ≤ bil Y v v) (Z : Ten J j) : |wLeg S h X Z| ≤ wLeg S h Y Z := by
  have up := leg_lift (fun _ => S) (fun _ => hS) h X Y (fun v => (le_abs_self _).trans (hXY v)) Z
  have lo := leg_lift (fun _ => S) (fun _ => hS) h ((-1:ℝ) • Y) X (fun v => by
    rw [bil_smul]; have := neg_abs_le (bil X v v); have := hXY v; linarith) Z
  have e1 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp ((-1:ℝ) • Y) h Z)) Z=(-1)*wLeg S h Y Z :=
    wLeg_smul S h (-1) Y Z
  have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp X h Z)) Z=wLeg S h X Z := rfl
  have e3 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp Y h Z)) Z=wLeg S h Y Z := rfl
  rw [e2,e3] at up; rw [e1,e2] at lo
  rw [abs_le]; constructor <;> linarith

/-- **le:dir-return, first line, with `D_T`** (tensor form): from the one-leg bound
`|⟨v,SDv⟩+⟨v,Λv⟩|≤⟨v,Yv⟩`, `|⟨𝒮Z,∑_hD_hZ⟩+∑_hW_h(Λ)|≤∑_hW_h(Y)`. -/
theorem ret_first_ten {S D Λ Y : Matrix J J ℝ} (hS : Sᵀ=S) (hP : S.PosSemidef)
    (hleg : ∀ v : J → ℝ,|bil (S*D) v v+bil Λ v v| ≤ bil Y v v) (Z : Ten J j) :
    |inner ℝ (prodOp (fun _ => S) Z) (cSum D Z)+∑ h,wLeg S h Λ Z| ≤ ∑ h,wLeg S h Y Z := by
  rw [inner_S_cSum S D hS Z,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  rw [← wLeg_add]
  exact wLeg_abs_form hP h (fun v => by rw [bil_add]; exact hleg v) Z

/-- The one-leg majorant of `ret_one` as a matrix: `κ‖v‖^2+C‖E_Rv‖^2+c‖v‖^2_w`. -/
theorem ret_major {n M : ℕ} [NeZero M] (κ C c : ℝ) (R : ℕ) (σ : ℝ) (v : SlabCoord (Site n M) → ℝ) :
    bil (κ • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+C • faceBand R+c • wdiag (faceWt σ)) v v=
      κ*∑ x,v x^2+C*bil (faceBand R) v v+c*∑ x,faceWt σ (jSite x)*v x^2 := by
  rw [bil_add,bil_add,bil_smul,bil_smul,bil_smul,bil_one_sq,← wsum_bil]
  congr 2
  simp only [wsum,Fintype.sum_sum_type,jSite,Sum.elim_inl,Sum.elim_inr,id]

end SlabHeat3D
