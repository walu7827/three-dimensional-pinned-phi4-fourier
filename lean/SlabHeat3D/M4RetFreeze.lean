import SlabHeat3D.M4RetPair3W

/-!
# M4, le:dir-return: freezing the position factors of the weighted three-link kernel

directional.tex (P2): "freezing midpoints and commuting fixed smooth position multipliers costs
`n^{-1}e^{CT_*}`". A position multiplier `φ(x)` in front of the weighted link commutes with an
exponentially local root up to `O(L_φ/n)` (`comm_lip`, `root_posMul`), so each link
`a_l^T(φS)Ea_p` is `φ(x_l)·a_l^TSEa_p` up to that error (`line_freeze`); the entrywise cube of
the frozen links is the product of the three position factors times the three-link kernel
(`cube3_posMul`, `kerM3_posMul`), and a sum of weights expands over the triples (`cube3_sum`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem mul_exp_half {μ x : ℝ} (hμ : 0<μ) (hx : 0 ≤ x) :
    x*Real.exp (-μ*x) ≤ (2/μ)*Real.exp (-(μ/2)*x) := by
  have h1 : μ*x/2 ≤ Real.exp (μ*x/2) := by
    have := Real.add_one_le_exp (μ*x/2); linarith
  have e : Real.exp (-μ*x)=Real.exp (-(μ/2)*x)*Real.exp (-(μ*x/2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hp : 0<Real.exp (μ*x/2) := Real.exp_pos _
  have : x*Real.exp (-(μ*x/2)) ≤ 2/μ := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ hp]
    rw [div_mul_eq_mul_div,le_div_iff₀ hμ]; linarith
  calc x*(Real.exp (-(μ/2)*x)*Real.exp (-(μ*x/2)))
      = (x*Real.exp (-(μ*x/2)))*Real.exp (-(μ/2)*x) := by ring
    _ ≤ (2/μ)*Real.exp (-(μ/2)*x) := by gcongr

/-- **A Lipschitz multiplier commutes with a local matrix** up to `Λ·Q·(2/μ)·S`. -/
theorem comm_lip (X : Matrix α β ℝ) (u : α → ℝ) (w : β → ℝ) (d : α → β → ℝ) {Q μ S Λ : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0<μ) (hS : 0 ≤ S) (hΛ : 0 ≤ Λ) (hd : ∀ a b,0 ≤ d a b)
    (hX : ∀ a b,|X a b| ≤ Q*Real.exp (-μ*d a b)) (hu : ∀ a b,|u a-w b| ≤ Λ*d a b)
    (hrow : ∀ a,∑ b,Real.exp (-(μ/2)*d a b) ≤ S) (hcol : ∀ b,∑ a,Real.exp (-(μ/2)*d a b) ≤ S) :
    ‖diagonal u*X-X*diagonal w‖ ≤ Λ*Q*(2/μ)*S := by
  refine opn_entry _ (fun a b => Λ*Q*(2/μ)*Real.exp (-(μ/2)*d a b)) (by positivity) (fun a b => ?_)
    (fun a => ?_) (fun b => ?_)
  · rw [sub_apply,diagonal_mul,mul_diagonal,show u a*X a b-X a b*w b=(u a-w b)*X a b by ring,abs_mul]
    calc abs (u a-w b)*abs (X a b) ≤ (Λ*d a b)*(Q*Real.exp (-μ*d a b)) :=
          mul_le_mul (hu a b) (hX a b) (abs_nonneg _) (by have := hd a b; positivity)
      _ = Λ*Q*(d a b*Real.exp (-μ*d a b)) := by ring
      _ ≤ Λ*Q*((2/μ)*Real.exp (-(μ/2)*d a b)) := mul_le_mul_of_nonneg_left (mul_exp_half hμ (hd a b)) (by positivity)
      _ = _ := by ring
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow a) (by positivity)
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hcol b) (by positivity)

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem posInc_posJ (φ : ℝ → ℝ) :
    (posInc : Matrix I J ℝ)*posJ φ=posMul φ*posInc := by
  ext i c
  rw [posJ_diag,mul_diagonal,posMul,diagonal_mul]
  rcases c with c|c <;> simp [posInc,lay,jSite] <;> split_ifs with h <;> simp [h]

theorem layer_lip {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ x-φ y| ≤ L*|x-y|) (hn : 0<n) (i j : I) :
    |φ (((i.1:ℕ):ℝ)/n)-φ (((j.1:ℕ):ℝ)/n)| ≤ (L/n)*slabDistance i j := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have mem : ∀ l : Fin (n+1),(((l:ℕ):ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := fun l =>
    ⟨by positivity,by rw [div_le_one hn']; exact_mod_cast Nat.lt_succ_iff.mp l.isLt⟩
  refine (hφ _ (mem i.1) _ (mem j.1)).trans ?_
  have key : |((i.1:ℕ):ℝ)-((j.1:ℕ):ℝ)| ≤ slabDistance i j := by
    unfold slabDistance slabSteps
    have : |((i.1:ℕ):ℝ)-((j.1:ℕ):ℝ)|=(((((j.1:ℕ):ℤ)-((i.1:ℕ):ℤ)).natAbs:ℕ):ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rw [abs_sub_comm]
    rw [this]
    have := Nat.cast_nonneg (α:=ℝ) ((j.2.1-i.2.1).valMinAbs.natAbs)
    have := Nat.cast_nonneg (α:=ℝ) ((j.2.2-i.2.2).valMinAbs.natAbs)
    push_cast at *; linarith
  calc L*|((i.1:ℕ):ℝ)/n-((j.1:ℕ):ℝ)/n|=(L/n)*|((i.1:ℕ):ℝ)-((j.1:ℕ):ℝ)| := by
        rw [← sub_div,abs_div,abs_of_pos hn']; ring
    _ ≤ (L/n)*slabDistance i j := by gcongr

/-- **A root commutes with a Lipschitz layer multiplier** up to `O(L/n)`. -/
theorem root_posMul (A : Matrix I I ℝ) {La t : ℝ} (hLa : 0 ≤ La) (ht : 0<t)
    (hA : ∀ i j,|A i j| ≤ La*Real.exp (-t*slabDistance i j)) {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ x-φ y| ≤ L*|x-y|) (hn : 0<n) :
    ‖posMul φ*A-A*posMul φ‖ ≤ (L/n)*La*(2/t)*(2*(1+1/(t/2)))^3 := by
  unfold posMul
  refine comm_lip A _ _ slabDistance hLa ht (by positivity) (by positivity) (fun i j => Nat.cast_nonneg (slabSteps i j)) hA
    (fun i j => layer_lip hL hφ hn i j) (fun i => slab_exponential_sum i (by positivity)) (fun j => ?_)
  simpa only [slabDist_symm' _ j] using slab_exponential_sum j (show 0<t/2 by positivity)

/-- **Freezing one link**: `a^T(φS)Ea'` against `φ(x)·a^TSEa'`. -/
theorem line_freeze (A : Matrix I I ℝ) (φ : ℝ → ℝ) (E : Matrix J J ℝ) :
    ‖lineM A (posJ φ*E)-posMul φ*lineM A E‖ ≤ ‖posMul φ*A-A*posMul φ‖*‖E‖*‖A‖ := by
  have e : lineM A (posJ φ*E)-posMul φ*lineM A E=
      -((posMul φ*A-A*posMul φ)*(posInc : Matrix I J ℝ)*E*(rowsF A)ᵀ) := by
    have h1 : ∀ X : Matrix J I ℝ,(posInc : Matrix I J ℝ)*((posJ φ*X : Matrix J I ℝ))=posMul φ*((posInc : Matrix I J ℝ)*X) := by
      intro X; rw [← Matrix.mul_assoc,posInc_posJ,Matrix.mul_assoc]
    simp only [lineM,rowsF_eq,Matrix.mul_assoc,h1,Matrix.sub_mul,neg_sub]
  rw [e,norm_neg]
  calc _ ≤ ‖(posMul φ*A-A*posMul φ)*(posInc : Matrix I J ℝ)*E‖*‖(rowsF A)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(posMul φ*A-A*posMul φ)*(posInc : Matrix I J ℝ)‖*‖E‖*‖A‖ := by
        rw [opn_tr]; gcongr; exact Matrix.l2_opNorm_mul _ _; exact rowsF_norm A
    _ ≤ ‖posMul φ*A-A*posMul φ‖*‖E‖*‖A‖ := by
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) posInc_norm)

/-- **The cube of frozen links**: the three position factors multiply. -/
theorem cube3_posMul (φ : Fin 3 → ℝ → ℝ) (L : Fin 3 → Matrix I I ℝ) :
    cube3 (fun l => posMul (φ l)*L l)=posMul (fun x => φ 0 x*φ 1 x*φ 2 x)*cube3 L := by
  ext a b; simp [cube3,posMul,hadamard_apply,diagonal_mul]; ring

theorem momT_posMul (φ : ℝ → ℝ) :
    (momT : Matrix I J ℝ)ᵀ*posMul φ=posJ φ*(momT : Matrix I J ℝ)ᵀ := by
  ext c i
  rw [posJ_diag,diagonal_mul,posMul,mul_diagonal]
  rcases c with c|c <;> simp [momT,lay,jSite] <;> split_ifs with h <;> simp [h]

theorem kerM3_posMul (A : Matrix I I ℝ) (φ : Fin 3 → ℝ → ℝ) (E : Fin 3 → Matrix J J ℝ) :
    (momT : Matrix I J ℝ)ᵀ*cube3 (fun l => posMul (φ l)*lineM A (E l))*momT=
      posJ (fun x => φ 0 x*φ 1 x*φ 2 x)*kerM3 A E := by
  rw [cube3_posMul,← Matrix.mul_assoc,momT_posMul,kerM3]
  rw [Matrix.mul_assoc (posJ (n:=n) (M:=M) _) ((momT : Matrix I J ℝ)ᵀ) _]
  exact Matrix.mul_assoc (posJ (n:=n) (M:=M) _) _ _

/-- **A sum of links expands over the triples.** -/
theorem cube3_sum {ι : Type} [Fintype ι] [DecidableEq ι] (L : Fin 3 → ι → Matrix I I ℝ) :
    cube3 (fun l => ∑ r,L l r)=∑ r : Fin 3 → ι,cube3 (fun l => L l (r l)) := by
  ext a b
  simp only [cube3,hadamard_apply,Matrix.sum_apply]
  rw [show (∑ r,L 0 r a b)*(∑ r,L 1 r a b)*(∑ r,L 2 r a b)=∏ l : Fin 3,∑ r,L l r a b by
    rw [Fin.prod_univ_three],Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp only [Fin.prod_univ_three]

theorem lineM_sum {ι : Type} [Fintype ι] (A : Matrix I I ℝ) (X : ι → Matrix J J ℝ) :
    lineM A (∑ r,X r)=∑ r,lineM A (X r) := by
  simp only [lineM,Matrix.mul_sum,Matrix.sum_mul]

/-- **The weighted kernel with frozen position factors**: for a weight `∑_rφ_r(x)P_r`, the
three-link kernel is `∑_{\vec r}φ_{r_0}φ_{r_1}φ_{r_2}(x)K_3(P_{r_l}E)` up to the commutators. -/
theorem kerM_freeze {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix I I ℝ) (φ : ι → ℝ → ℝ)
    (P : ι → Matrix J J ℝ) (E : Matrix J J ℝ) {B : ℝ}
    (hB : ‖∑ r,lineM A (posJ (φ r)*(P r*E))‖ ≤ B) (hB' : ‖∑ r,posMul (φ r)*lineM A (P r*E)‖ ≤ B) :
    ‖kerM A ((∑ r,posJ (φ r)*P r)*E)-∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
        kerM3 A (fun l => P (r l)*E)‖ ≤
      (∑ r,‖posMul (φ r)*A-A*posMul (φ r)‖*‖P r*E‖*‖A‖)*(3*B^2) := by
  have hl : lineM A ((∑ r,posJ (φ r)*P r)*E)=∑ r,lineM A (posJ (φ r)*(P r*E)) := by
    rw [Matrix.sum_mul,lineM_sum]; simp only [Matrix.mul_assoc]
  have hk : ∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*kerM3 A (fun l => P (r l)*E)=
      (momT : Matrix I J ℝ)ᵀ*cubeM (∑ r,posMul (φ r)*lineM A (P r*E))*momT := by
    rw [show cubeM (∑ r,posMul (φ r)*lineM A (P r*E))=cube3 (fun _ => ∑ r,posMul (φ r)*lineM A (P r*E)) from rfl,
      cube3_sum (fun _ r => posMul (φ r)*lineM A (P r*E)),Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [← kerM3_posMul A (fun l => φ (r l)) (fun l => P (r l)*E)]
  rw [hk,kerM,hl,← Matrix.sub_mul,← Matrix.mul_sub]
  refine (sandwich_norm _).trans ((cube_diff _ _).trans ?_)
  have hd : ‖∑ r,lineM A (posJ (φ r)*(P r*E))-∑ r,posMul (φ r)*lineM A (P r*E)‖ ≤
      ∑ r,‖posMul (φ r)*A-A*posMul (φ r)‖*‖P r*E‖*‖A‖ := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r _ => line_freeze A (φ r) (P r*E))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h2 : ‖∑ r,lineM A (posJ (φ r)*(P r*E))‖^2+‖∑ r,lineM A (posJ (φ r)*(P r*E))‖*
      ‖∑ r,posMul (φ r)*lineM A (P r*E)‖+‖∑ r,posMul (φ r)*lineM A (P r*E)‖^2 ≤ 3*B^2 := by
    have := mul_le_mul hB hB' (norm_nonneg _) hB0
    nlinarith [norm_nonneg (∑ r,lineM A (posJ (φ r)*(P r*E))),norm_nonneg (∑ r,posMul (φ r)*lineM A (P r*E))]
  exact mul_le_mul hd h2 (by positivity) ((norm_nonneg _).trans hd)

end
end SlabHeat3D
