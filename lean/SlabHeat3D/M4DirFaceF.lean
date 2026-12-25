import SlabHeat3D.M4DirRiseSlab
import SlabHeat3D.M4DirFacePay

/-!
# M4, pr:dir-energy: the face term `F` through le:dir-face, first line

directional.tex, proof of le:dir-face: "Solve eq:dir-sum for `𝖢_jZ_i`. Apart from `I_i` every term is
divided by `n` and costs `n^{-1}` times a coarse factor." The transport and the face payment leave on
each level the term `(A_2+D_{\rm face}+2b_0D_H)F` with `F=\sum_r‖(D_b)_r𝖢_jZ‖^2`, the right side of
le:dir-face (third line). By the first line (`dir_face_first`, `face_first_sq`) on every leg,
`F\le(d+3)(2(Q/n)^2+2(εc)^2)` with `Q=‖W‖+|s|‖X‖+|b_0|‖G‖` (`face_F`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

/-- **The face term through le:dir-face, first line.** -/
theorem face_F {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ S ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (_ : 0<n) {κ : ℝ} (_ : 0<κ)
      (d : ℕ) (X W G : Ten (SlabCoord (Site n M)) (d+3)) (Y : Ten (SlabCoord (Site n M)) (d+1)) (s b0 b : ℝ)
      (_ : (n:ℝ) • cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ X=
        W+s • X-((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d Y-b0 • G)
      (_ : ∀ (r' : Fin (d+1)) (l : Fin (n+1)),‖legOp (layerP (n:=n) (M:=M) l) r' Y‖ ≤ b),
      ∑ r : Fin (d+3),‖legOp (depthFace (n:=n) (M:=M) κ) r
          (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ X)‖^2 ≤
        (d+3)*(2*((‖W‖+(|s|)*‖X‖+(|b0|)*‖G‖)/n)^2+
          2*(ε*(Real.sqrt (((d:ℝ)+1)^2*(3*(S^2*(1/ν^2)^2)+d*(1/ν^2)^3)*
            (((d:ℝ)+1)*(2/(1-Real.exp (-2*min κ (t/2))))))*b))^2) := by
  obtain ⟨t,tp,S,hS,first⟩ := dir_face_first hν
  refine ⟨t,tp,S,hS,?_⟩
  intro n M _ ε hε hs hn κ hκ d X W G Y s b0 b heq hY
  have hb : 0 ≤ b := (norm_nonneg _).trans (hY 0 0)
  have each : ∀ r : Fin (d+3),‖legOp (depthFace (n:=n) (M:=M) κ) r
      (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ X)‖^2 ≤
      2*((‖W‖+(|s|)*‖X‖+(|b0|)*‖G‖)/n)^2+
        2*(ε*(Real.sqrt (((d:ℝ)+1)^2*(3*(S^2*(1/ν^2)^2)+d*(1/ν^2)^3)*
          (((d:ℝ)+1)*(2/(1-Real.exp (-2*min κ (t/2))))))*b))^2 := by
    intro r
    have h := first n M hε hs hn hκ d X W G Y s b0 b heq hY r
    exact face_first_sq (by exact_mod_cast hn) (norm_nonneg _) (by positivity) (by positivity) h
  refine (sum_le_sum fun r _ => each r).trans (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

/-- **The depth weight decreases in its rate**: for `b'\le b`, `‖(D_b)_rx‖\le‖(D_{b'})_rx‖`. This unifies
the depth weights `D_b` that the different face weights produce through le:dir-face (third line). -/
theorem depthFace_mono {n M : ℕ} [NeZero M] {j : ℕ} {b b' : ℝ} (hb : b' ≤ b) (r : Fin j)
    (x : Ten (SlabCoord (Site n M)) j) :
    ‖legOp (depthFace (n:=n) (M:=M) b) r x‖^2 ≤ ‖legOp (depthFace (n:=n) (M:=M) b') r x‖^2 := by
  unfold depthFace
  rw [norm_legOp_diag_sq,norm_legOp_diag_sq]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hd : (0:ℝ) ≤ endDepth (jSite (a r)).1 := Nat.cast_nonneg _
  have : Real.exp (-b*(endDepth (jSite (a r)).1:ℝ)) ≤ Real.exp (-b'*(endDepth (jSite (a r)).1:ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact pow_le_pow_left₀ (Real.exp_pos _).le this 2

end SlabHeat3D
