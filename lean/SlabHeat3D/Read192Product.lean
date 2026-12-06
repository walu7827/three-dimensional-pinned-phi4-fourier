import SlabHeat3D.Read192Birth
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

omit [DecidableEq ι] in
theorem op192 {A : Matrix ι κ ℝ} {D : ℝ} (hd : 0≤D) (h : ArrayOperatorBound A D) :
    ‖A‖≤D := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro y
  change ‖WithLp.toLp 2 (A *ᵥ y.ofLp)‖≤D*‖y‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact h y.ofLp

theorem transpose_norm192 (A : Matrix ι κ ℝ) : ‖Aᵀ‖=‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

/-- A common input accuracy for multiplying two rectangular approximations.
The bound uses only the two original operator norms. -/
theorem product_accuracy192 {C D δ : ℝ} (hc : 0≤C) (hd : 0≤D) (h : 0<δ) :
    ∃ η : ℝ,0<η ∧ ∀ {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
      (A F : Matrix ι κ ℝ) (B G : Matrix κ τ ℝ),
      ‖A‖≤C → ‖B‖≤D → ‖A-F‖≤η → ‖B-G‖≤η → ‖A*B-F*G‖≤δ := by
  let η := min 1 (δ/(C+D+1))
  have pos : 0<C+D+1 := by positivity
  refine ⟨η,by unfold η; positivity,?_⟩
  intro i j k _ _ _ _ _ _ A F B G ha hb hf hg
  have hp := (norm_nonneg _).trans hf
  have b : ‖F‖≤C+1 := by
    have u := norm_sub_le A (A-F)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add ha (hf.trans (min_le_left _ _)))
  rw [show A*B-F*G=(A-F)*B+F*(B-G) by rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul _ _)
    (Matrix.l2_opNorm_mul _ _)).trans ?_)
  refine (add_le_add (mul_le_mul hf hb (norm_nonneg _) hp)
    (mul_le_mul b hg (norm_nonneg _) (by positivity))).trans ?_
  have q : η*(C+D+1)≤δ := (le_div_iff₀ pos).mp (min_le_right _ _)
  linarith only [q]

def near192 (u : ι → S) (v : κ → S) (r : ℕ) (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j,r<slabSteps (u i) (v j) → A i j=0

omit [NeZero M] [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] in
theorem near_product192 {u : ι → S} {v : κ → S} {w : τ → S} {r d : ℕ}
    {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ} (h : near192 u v r A) (b : near192 v w d B) :
    near192 u w (r+d) (A*B) := by
  intro i j far
  rw [mul_apply]
  refine sum_eq_zero fun k _ => ?_
  have t := slab_steps_triangle (u i) (v k) (w j)
  by_cases e : r<slabSteps (u i) (v k)
  · rw [h i k e,zero_mul]
  · rw [b k j (by omega),mul_zero]

omit [NeZero M] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem near_transpose192 {u : ι → S} {v : κ → S} {r : ℕ}
    {A : Matrix ι κ ℝ} (h : near192 u v r A) : near192 v u r Aᵀ :=
  fun i j far => h j i (by rwa [slab_steps_symm])

end
end SlabHeat3D.EulerSum
