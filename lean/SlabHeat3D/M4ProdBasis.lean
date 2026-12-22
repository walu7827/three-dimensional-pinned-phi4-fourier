import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# M4: product eigenbases of tensors (the spectral decomposition in le:gr-layer)

growing.tex, le:gr-layer, third bound: "Decompose `C_j^0` into free-end cosines,
transverse Fourier modes and polarizations." For a one-leg orthonormal basis
`e_β` of `ℂ^J` the products `E_α(t)=∏_m e_{α_m}(t_m)` form an orthonormal basis of
the degree-`j` tensors (any finite leg set `ι`). We record orthonormality,
completeness, the coefficient expansion, Parseval, and Pythagoras for finite
combinations, in plain coordinates.
-/

namespace SlabHeat3D.ProdBasis
open Finset Function
open scoped ComplexConjugate
noncomputable section

variable {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

/-- Orthonormality of a family of complex vectors. -/
def Orth (e : B → J → ℂ) : Prop := ∀ β β',∑ x,conj (e β x)*e β' x=if β=β' then 1 else 0

/-- Completeness: `∑_βe_β(x)\overline{e_β(y)}=δ_{xy}`. -/
def Compl (e : B → J → ℂ) : Prop := ∀ x y,∑ β,e β x*conj (e β y)=if x=y then 1 else 0

theorem compl_of_orth {e : B → J → ℂ} (ho : Orth e) (hc : Fintype.card B=Fintype.card J) : Compl e := by
  set v : B → EuclideanSpace ℂ J := fun β => WithLp.toLp 2 (e β)
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro β β'
    simp only [v,PiLp.inner_apply,RCLike.inner_apply]
    rw [← ho β β']
    exact sum_congr rfl fun x _ => by ring
  intro x y
  haveI : Nonempty B := Fintype.card_pos_iff.mp (hc ▸ Fintype.card_pos_iff.mpr ⟨x⟩)
  have hsp : Submodule.span ℂ (Set.range v)=⊤ :=
    hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hc])
  let ob := OrthonormalBasis.mk hon hsp.ge
  have h := ob.sum_repr' (EuclideanSpace.single y (1:ℂ))
  have h2 := congrArg (fun w : EuclideanSpace ℂ J => w x) h
  simp only [ob,OrthonormalBasis.coe_mk,v,EuclideanSpace.inner_single_right,one_mul] at h2
  rw [WithLp.ofLp_sum] at h2
  simp only [Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,EuclideanSpace.single_apply] at h2
  rw [← h2]
  exact sum_congr rfl fun β _ => by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product vectors `E_α(t)=∏_me_{α_m}(t_m)`. -/
def prodVec (e : B → J → ℂ) (α : ι → B) (t : ι → J) : ℂ := ∏ m,e (α m) (t m)

theorem prod_orth {e : B → J → ℂ} (ho : Orth e) : Orth (prodVec (ι:=ι) e) := by
  unfold Orth at ho
  intro α α'
  simp only [prodVec,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m x => conj (e (α m) x)*e (α' m) x)]
  simp only [ho]
  by_cases h : α=α'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨m,hm⟩ : ∃ m,α m ≠ α' m := by by_contra! h'; exact h (funext h')
    exact prod_eq_zero (mem_univ m) (by rw [if_neg hm])

theorem prod_compl {e : B → J → ℂ} (hc : Compl e) : Compl (prodVec (ι:=ι) e) := by
  unfold Compl at hc
  intro t t'
  simp only [prodVec,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m β => e β (t m)*conj (e β (t' m)))]
  simp only [hc]
  by_cases h : t=t'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨m,hm⟩ : ∃ m,t m ≠ t' m := by by_contra! h'; exact h (funext h')
    exact prod_eq_zero (mem_univ m) (by rw [if_neg hm])

/-- Coefficients `c_α=∑_t\overline{E_α(t)}Z(t)`. -/
def coef (E : B → J → ℂ) (Z : J → ℂ) (β : B) : ℂ := ∑ x,conj (E β x)*Z x

theorem expand {E : B → J → ℂ} (hc : Compl E) (Z : J → ℂ) (x : J) : Z x=∑ β,coef E Z β*E β x := by
  simp only [coef,sum_mul]
  rw [sum_comm]
  have : ∀ y,∑ β,conj (E β y)*Z y*E β x=(if x=y then 1 else 0)*Z y := by
    intro y; rw [← hc x y,sum_mul]; exact sum_congr rfl fun β _ => by ring
  simp only [this,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

/-- Pythagoras for finite combinations of an orthonormal family. -/
theorem pyth {E : B → J → ℂ} (ho : Orth E) (d : B → ℂ) :
    ∑ x,Complex.normSq (∑ β,d β*E β x)=∑ β,Complex.normSq (d β) := by
  unfold Orth at ho
  have h : ∀ x,(Complex.normSq (∑ β,d β*E β x):ℂ)=∑ β,∑ β',conj (d β)*d β'*(conj (E β x)*E β' x) := by
    intro x
    rw [Complex.normSq_eq_conj_mul_self,map_sum,sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun β' _ => ?_
    simp only [map_mul]; ring
  apply Complex.ofReal_injective
  push_cast
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,ho,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [Complex.normSq_eq_conj_mul_self]

theorem parseval {E : B → J → ℂ} (ho : Orth E) (hc : Compl E) (Z : J → ℂ) :
    ∑ x,Complex.normSq (Z x)=∑ β,Complex.normSq (coef E Z β) := by
  conv_lhs => rw [show Z=fun x => ∑ β,coef E Z β*E β x from funext (expand hc Z)]
  exact pyth ho _

end

end SlabHeat3D.ProdBasis
