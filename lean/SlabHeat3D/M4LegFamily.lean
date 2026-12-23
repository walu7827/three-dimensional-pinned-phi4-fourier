import SlabHeat3D.M4FlowCompare
import SlabHeat3D.M4GrShiftLayer

/-!
# M4, le:gr-shift: one-leg bounds through a family of seminorms

A one-leg bound `|Av|≤∑_kc_k|B_kv|` on vectors lifts to tensors,
`‖A_iW‖≤∑_kc_k‖(B_k)_iW‖`: on each fibre of the other legs it is the vector
bound, and the fibre sums are combined by Minkowski's inequality. Used with
`B_k` the identity and the layer projections `E_l`, so that a propagation
difference is paid by `‖W‖` and the face-layer norms `‖E_{i,l}W‖` of gr-layer.
Also the Schur bound for matrices with face-local entries
`|G_{bc}|≤Qe^{-τ(d(b)+d(c)+|b_⊥-c_⊥|)}`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix Tensor FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

section family
variable {X : Type} [Fintype X] [DecidableEq X]

theorem en_fibre_sq {j : ℕ} (r : Fin j) (K : Ten X j) (ρ : {i // i ≠ r} → X) :
    en (fibre r K ρ)^2=∑ c,fibre r K ρ c^2 := by
  rw [en_sq]; simp [dotProduct,sq]

theorem norm_eq_fibre {j : ℕ} (r : Fin j) (K : Ten X j) :
    ‖K‖=‖(WithLp.toLp 2 fun ρ => en (fibre r K ρ) : EuclideanSpace ℝ ({i // i ≠ r} → X))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_fibre r,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact sum_congr rfl fun ρ _ => (en_fibre_sq r K ρ).symm

theorem fibre_legOp_vec (A : Matrix X X ℝ) {j : ℕ} (r : Fin j) (K : Ten X j) (ρ : {i // i ≠ r} → X) :
    fibre r (legOp A r K) ρ=A *ᵥ fibre r K ρ := by
  ext c; rw [fibre_legOp]; rfl

/-- **Lifting a family bound to one leg.** -/
theorem legOp_family {ι : Type*} (S : Finset ι) (A : Matrix X X ℝ) (B : ι → Matrix X X ℝ) (c : ι → ℝ)
    (hc : ∀ k ∈ S,0 ≤ c k) (h : ∀ v,en (A *ᵥ v) ≤ ∑ k ∈ S,c k*en (B k *ᵥ v)) {j : ℕ} (r : Fin j)
    (K : Ten X j) : ‖legOp A r K‖ ≤ ∑ k ∈ S,c k*‖legOp (B k) r K‖ := by
  set Y := {i // i ≠ r} → X
  let F : ι → EuclideanSpace ℝ Y := fun k => WithLp.toLp 2 fun ρ => en (fibre r (legOp (B k) r K) ρ)
  have hF : ∀ k,‖F k‖=‖legOp (B k) r K‖ := fun k => (norm_eq_fibre r _).symm
  rw [norm_eq_fibre r]
  have dom : ‖(WithLp.toLp 2 fun ρ => en (fibre r (legOp A r K) ρ) : EuclideanSpace ℝ Y)‖ ≤
      ‖∑ k ∈ S,c k • F k‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine sum_le_sum fun ρ _ => ?_
    have e1 : (∑ k ∈ S,c k • F k).ofLp ρ=∑ k ∈ S,c k*en (fibre r (legOp (B k) r K) ρ) := by
      simp [F,WithLp.ofLp_sum]
    rw [e1,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    have p0 : 0 ≤ en (fibre r (legOp A r K) ρ) := norm_nonneg _
    have hb := h (fibre r K ρ)
    simp only [← fibre_legOp_vec] at hb
    exact pow_le_pow_left₀ p0 hb 2
  refine dom.trans ((norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k hk => ?_)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc k hk),hF]

end family

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem face_sum {s : ℝ} (hs : 0<s) (x : I) :
    ∑ y : I,Real.exp (-s*faceDist x y) ≤ 4*(1+1/s)*(2*(1+1/s))^2 := by
  calc ∑ y : I,Real.exp (-s*faceDist x y)
      ≤ ∑ y : I,Real.exp (-s*(min y.1.val (n-y.1.val):ℕ))*
          (Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ))) := by
        refine sum_le_sum fun y _ => ?_
        rw [faceDist_exp]
        have : Real.exp (-s*faceDepth x) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : (0:ℝ) ≤ faceDepth x := Nat.cast_nonneg _; nlinarith)
        have h0 : 0 ≤ Real.exp (-s*faceDepth y)*(Real.exp (-s*((y.2.1-x.2.1).valMinAbs.natAbs:ℕ))*
            Real.exp (-s*((y.2.2-x.2.2).valMinAbs.natAbs:ℕ))) := by positivity
        unfold faceDepth at *
        nlinarith
    _ = (∑ h : Fin (n+1),Real.exp (-s*(min h.val (n-h.val):ℕ)))*
          ∑ w : Face M,Real.exp (-s*((w.1-x.2.1).valMinAbs.natAbs:ℕ))*Real.exp (-s*((w.2-x.2.2).valMinAbs.natAbs:ℕ)) := by
        rw [Fintype.sum_prod_type,sum_mul]
        simp only [mul_sum]
    _ ≤ _ := mul_le_mul (depth_sum hs) (trans_sum hs x) (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem faceDist_symm (x y : I) : faceDist x y=faceDist y x := by
  have e : ∀ a b : ZMod M,(b-a).valMinAbs.natAbs=(a-b).valMinAbs.natAbs := fun a b => by
    rw [←neg_sub a b,ZMod.natAbs_valMinAbs_neg]
  unfold faceDist trd; rw [e x.2.1,e x.2.2]; ring

/-- **Schur bound for face-local matrices** on one leg. -/
theorem face_schur {τ Q : ℝ} (hτ : 0<τ) (hQ : 0 ≤ Q) (G : Matrix J J ℝ)
    (hG : ∀ b c,|G b c| ≤ Q*Real.exp (-τ*faceDist (jSite b) (jSite c))) (v : J → ℝ) :
    en (G *ᵥ v) ≤ 2*Q*(4*(1+1/τ)*(2*(1+1/τ))^2)*en v := by
  set N := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hN : 0 ≤ N := by positivity
  have row : ∀ b,∑ c,|G b c| ≤ 2*Q*N := by
    intro b
    calc ∑ c,|G b c| ≤ ∑ c,Q*Real.exp (-τ*faceDist (jSite b) (jSite c)) := sum_le_sum fun c _ => hG b c
      _ = 2*Q*∑ y : I,Real.exp (-τ*faceDist (jSite b) y) := by
          rw [Fintype.sum_sum_type,← mul_sum,← mul_sum]; simp [jSite]; ring
      _ ≤ 2*Q*N := mul_le_mul_of_nonneg_left (face_sum hτ _) (by positivity)
  have col : ∀ c,∑ b,|G b c| ≤ 2*Q*N := by
    intro c
    calc ∑ b,|G b c| ≤ ∑ b,Q*Real.exp (-τ*faceDist (jSite c) (jSite b)) :=
          sum_le_sum fun b _ => (hG b c).trans (by rw [faceDist_symm])
      _ = 2*Q*∑ y : I,Real.exp (-τ*faceDist (jSite c) y) := by
          rw [Fintype.sum_sum_type,← mul_sum,← mul_sum]; simp [jSite]; ring
      _ ≤ 2*Q*N := mul_le_mul_of_nonneg_left (face_sum hτ _) (by positivity)
  have sc := schur_rc G (by positivity) row col v
  have e1 : en (G *ᵥ v)^2=∑ c,(∑ s,G c s*v s)^2 := by rw [en_sq]; simp [dotProduct,mulVec,sq]
  have e2 : en v^2=∑ c,v c^2 := by rw [en_sq]; simp [dotProduct,sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,e1,e2]
  nlinarith [sum_nonneg fun c (_ : c ∈ univ) => sq_nonneg (v c)]

end slab

end

end SlabHeat3D.EulerSum
