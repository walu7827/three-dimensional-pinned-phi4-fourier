import SlabHeat3D.DiagonalDriftForm
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


open scoped ComplexConjugate
variable {Z : Type*} {k : ℕ}
local notation "X" => Fin k → Z

def symmetricTensors (Z : Type*) (k : ℕ) : Submodule ℂ ((Fin k → Z) → ℂ) where
  carrier := {K | ∀ p t,K (slotPerm p t)=K t}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y a b p t; exact congrArg₂ (· + ·) (a p t) (b p t)
  smul_mem' := by intro c x a p t; exact congrArg (c * ·) (a p t)

local notation "S" => symmetricTensors Z k

def tensorConj (H : S) : S :=
  ⟨fun t => conj (H.val t),fun p t => congrArg (starRingEnd ℂ) (H.property p t)⟩

theorem tensor_conj_twice (H : S) : tensorConj (tensorConj H)=H := by
  apply Subtype.ext
  funext t
  exact starRingEnd_self_apply (H.val t)

variable [Fintype Z]

theorem tensor_self_pair (H : X → ℂ) : (∑ t,conj (H t)*H t)=(cMass H:ℂ) := by
  simp only [cMass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

/-- Use conjugated test coordinates to identify the complex linear
dual. This retains the paper's conjugation on the left of the Gibbs
pairing when the test is tensorConj H. -/
def tensorGramDual (A : (X → ℂ) →ₗ[ℂ] (X → ℂ)) : S →ₗ[ℂ] Module.Dual ℂ S :=
  LinearMap.mk₂ ℂ (fun K H => ∑ t,H.val t*A K.val t)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
    (by intros; simp [add_mul,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc])

theorem tensor_gram_bijective (A : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (sym : ∀ K p t,A K (slotPerm p t)=A K t) {δ : ℝ} (hd : 0≤δ) (lt : δ<1)
    (near : ∀ K : S,(∑ t,‖A K.val t-K.val t‖^2)≤δ^2*cMass K.val) :
    Function.Bijective (tensorGramDual A) := by
  have inj : Function.Injective (tensorGramDual A) := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro K h
    let y : S := ⟨A K.val,sym _⟩
    have e := LinearMap.congr_fun h (tensorConj y)
    change (∑ t,conj (A K.val t)*A K.val t)=0 at e
    rw [tensor_self_pair,Complex.ofReal_eq_zero] at e
    have z (t : X) : A K.val t=0 := by
      have w := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖A K.val i‖)).mp e t (mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp w)
    have b := near K
    simp only [z,zero_sub,norm_neg] at b
    have w : cMass K.val=0 := by
      by_contra ne
      have pos := lt_of_le_of_ne (c_mass_nonneg K.val) (Ne.symm ne)
      exact (not_lt_of_ge b) (mul_lt_of_lt_one_left pos (by nlinarith))
    apply Subtype.ext
    funext t
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖K.val i‖)).mp w t (mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp v)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj⟩

/-- Testing with the symmetric error itself turns the independent
two-test estimate into the ordinary coefficient operator bound. -/
theorem symmetric_error_norm (w : S) {r : ℝ} (hr : 0≤r)
    (h : ∀ H : S,‖∑ t,conj (H.val t)*w.val t‖≤cLength H.val*r) :
    cLength w.val≤r := by
  have e := h w
  rw [tensor_self_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg _),
    ←c_length_sq,sq] at e
  rcases (Real.sqrt_nonneg (cMass w.val)).eq_or_lt with z|p
  · exact z.ge.trans hr
  · exact le_of_mul_le_mul_left e p

end
end SlabHeat3D
