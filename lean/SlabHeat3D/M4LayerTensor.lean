import SlabHeat3D.M4LayerCount
import SlabHeat3D.M4GrV

/-!
# M4: the counting bound for real tensors and a one-leg generator

For a real one-leg matrix `S` with `S^T=-S` and a complete orthonormal complex
eigenbasis `Se_β=iλ_βe_β`, the coefficients of a real tensor `Z` in the product
basis turn `𝖲_j=∑_m S_m` into multiplication by `iΩ(α)`, `Ω(α)=∑_mλ(α_m)`.
With `tensor_layer_count` this gives (`layer_mass_bound`)
`∑_{t_i∈L}Z(t)²≤2Nb‖Z‖²+2δ^{-2}‖𝖲_jZ‖²`: le:gr-layer's third bound in abstract form
("the part where the total signed frequency exceeds `n^{-1/8}` has norm at most
`n^{-1/8+o(1)}`" is the `δ^{-2}` term).
-/

namespace SlabHeat3D.ProdBasis
open Finset Function Tensor
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

theorem sp_eta {X : Type*} {j : ℕ} (i : Fin j) (α : Fin j → X) : sp i (α i) (fun m => α m)=α := by
  funext m
  by_cases h : m=i
  · subst h; exact sp_self _ _ _
  · exact sp_ne i _ _ ⟨m,h⟩

theorem update_sp {X : Type*} {j : ℕ} [DecidableEq X] (i : Fin j) (x s : X) (ρ : {m // m ≠ i} → X) :
    update (sp i x ρ) i s=sp i s ρ := by
  funext m
  by_cases h : m=i
  · subst h; rw [update_self,sp_self]
  · rw [update_of_ne h]; exact (sp_ne i x ρ ⟨m,h⟩).trans (sp_ne i s ρ ⟨m,h⟩).symm

/-- The complex coefficients of a real tensor. -/
def tcoef (e : B → J → ℂ) {j : ℕ} (Z : Ten J j) (α : Fin j → B) : ℂ :=
  ∑ t,conj (prodVec e α t)*(Z.ofLp t:ℂ)

variable {e : B → J → ℂ}

/-- **A one-leg generator acts diagonally**: the coefficient of `S_mZ` is `iλ_{α_m}c_α`. -/
theorem tcoef_legOp (S : Matrix J J ℝ) (hS : S.transpose=-S) (lam : B → ℝ)
    (heig : ∀ β x,∑ y,(S x y:ℂ)*e β y=(Complex.I*lam β)*e β x) {j : ℕ} (m : Fin j) (Z : Ten J j)
    (α : Fin j → B) :
    tcoef e (legOp S m Z) α=(Complex.I*lam (α m))*tcoef e Z α := by
  have key : ∀ s,∑ x,conj (e (α m) x)*(S x s:ℂ)=(Complex.I*lam (α m))*conj (e (α m) s) := by
    intro s
    have h := heig (α m) s
    have hT : ∀ y,(S s y:ℂ)=-(S y s:ℂ) := by
      intro y
      have := congrFun (congrFun hS y) s
      simp only [Matrix.transpose_apply,Matrix.neg_apply] at this
      rw [this]; push_cast; ring
    simp only [hT,neg_mul,sum_neg_distrib] at h
    have h2 := congrArg conj h
    simp only [map_neg,map_sum,map_mul,Complex.conj_ofReal,Complex.conj_I] at h2
    have : ∑ x,conj (e (α m) x)*(S x s:ℂ)=∑ x,(S x s:ℂ)*conj (e (α m) x) :=
      sum_congr rfl fun x _ => by ring
    rw [this]
    linear_combination -h2
  conv_rhs => rw [← sp_eta m α]
  conv_lhs => rw [← sp_eta m α]
  simp only [tcoef,legOp_apply]
  rw [sum_sp m,sum_sp m]
  simp only [sp_self,update_sp,prodVec_sp,map_mul]
  set E' := prodVec e (fun m_1 : {m' // m' ≠ m} => α m_1)
  have l1 : ∑ x,∑ ρ,conj (e (α m) x)*conj (E' ρ)*((∑ s,S x s*Z.ofLp (sp m s ρ) : ℝ) : ℂ)=
      ∑ ρ,∑ s,(∑ x,conj (e (α m) x)*(S x s:ℂ))*(conj (E' ρ)*(Z.ofLp (sp m s ρ):ℂ)) := by
    push_cast
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [l1]
  simp only [key]
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem tcoef_cSum (S : Matrix J J ℝ) (hS : S.transpose=-S) (lam : B → ℝ)
    (heig : ∀ β x,∑ y,(S x y:ℂ)*e β y=(Complex.I*lam β)*e β x) {j : ℕ} (Z : Ten J j) (α : Fin j → B) :
    tcoef e (cSum S Z) α=(Complex.I*((∑ m,lam (α m):ℝ):ℂ))*tcoef e Z α := by
  have hlin : ∀ (Y : Fin j → Ten J j),tcoef e (∑ m,Y m) α=∑ m,tcoef e (Y m) α := by
    intro Y
    simp only [tcoef,WithLp.ofLp_sum,Finset.sum_apply]
    push_cast
    simp only [mul_sum]
    exact sum_comm
  rw [cSum,ContinuousLinearMap.sum_apply,hlin]
  simp only [tcoef_legOp S hS lam heig]
  push_cast
  rw [mul_sum,sum_mul]

theorem tparseval (ho : Orth e) (hc : Compl e) {j : ℕ} (Z : Ten J j) :
    ‖Z‖^2=∑ α,‖tcoef e Z α‖^2 := by
  have h := parseval (prod_orth (ι:=Fin j) ho) (prod_compl (ι:=Fin j) hc) (fun t => (Z.ofLp t:ℂ))
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.normSq_ofReal,Real.norm_eq_abs,sq_abs] at h ⊢
  rw [show (∑ t,Z.ofLp t^2)=∑ t,Z.ofLp t*Z.ofLp t from sum_congr rfl fun _ _ => sq _,h]
  exact sum_congr rfl fun α _ => (Complex.sq_norm _).symm

/-- **The layer mass bound for real tensors.** -/
theorem layer_mass_bound {K : Type*} [DecidableEq K] (ho : Orth e) (hc : Compl e) (L : Finset J) (κ : B → K)
    (hL : ∀ β β',κ β ≠ κ β' → ∑ x ∈ L,conj (e β x)*e β' x=0)
    {b : ℝ} (hb : ∀ β,∑ x ∈ L,‖e β x‖^2 ≤ b) (S : Matrix J J ℝ) (hS : S.transpose=-S) (lam : B → ℝ)
    (heig : ∀ β x,∑ y,(S x y:ℂ)*e β y=(Complex.I*lam β)*e β x) {δ : ℝ} (hδ : 0<δ) {N : ℕ}
    (hN : ∀ (k : K) (μ : ℝ),(univ.filter fun β => κ β=k ∧ |lam β-μ| ≤ δ).card ≤ N)
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Z.ofLp t^2 ≤ 2*N*b*‖Z‖^2+2/δ^2*‖cSum S Z‖^2 := by
  have h := tensor_layer_count ho L κ hL hb lam hδ hN i (tcoef e Z)
  have hex : ∀ t,(Z.ofLp t:ℂ)=∑ α,tcoef e Z α*prodVec e α t := fun t =>
    expand (E:=prodVec (ι:=Fin j) e) (prod_compl hc) (fun t => (Z.ofLp t:ℂ)) t
  simp only [← hex,Complex.normSq_ofReal] at h
  rw [tparseval ho hc Z,tparseval ho hc (cSum S Z)]
  simp only [tcoef_cSum S hS lam heig,norm_mul,Complex.norm_I,one_mul] at h ⊢
  simpa [sq] using h

end

end SlabHeat3D.ProdBasis
