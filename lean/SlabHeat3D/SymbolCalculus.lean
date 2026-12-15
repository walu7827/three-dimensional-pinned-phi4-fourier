import SlabHeat3D.ReflectedConvolution
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # M3, Lemma st-symbol: the reflected periodization is `f(P)`

Paper (proof of Lemma st-symbol): "Its restriction to the slab differs
from `f(P)` by an end-bounded matrix … because `P` is the even extension by
half a lattice step at each end followed by periodization with period
`2N`".

`reflMat_eigen` and `path_cos_eigen` show that `R=reflMat c N` and `P` act
on the cosine vectors `u_k(j)=cos((j+½)θ_k)`, `θ_k=kπ/N`, `0≤k<N`, by
`F(θ_k)` and `-2cosθ_k`. The `N` values `-2cosθ_k` are distinct, so the
`u_k` are an eigenbasis and `spectrum P={-2cosθ_k}`. Hence `R=cfc f P` for
every `f` with `f(-2cosθ_k)=F(θ_k)`, in particular for
`f(x)=F(arccos(-x/2))`. This is the matrix `f(P)` of the functional
calculus used in Lemma st-spec (`functional_reduction`).
-/

namespace SlabHeat3D
open Real Finset Matrix Polynomial Module

noncomputable section

variable {N : ℕ} [NeZero N]

theorem pathMatrix_selfAdjoint : IsSelfAdjoint (pathMatrix N) := by
  show (pathMatrix N)ᴴ=pathMatrix N
  ext i j
  simp only [conjTranspose_apply,star_trivial,pathMatrix]
  have e1 : ((j:ℕ)=(i:ℕ) ∧ (j:ℕ)=0) ↔ ((i:ℕ)=(j:ℕ) ∧ (i:ℕ)=0) := by omega
  have e2 : ((j:ℕ)=(i:ℕ) ∧ (j:ℕ)+1=N) ↔ ((i:ℕ)=(j:ℕ) ∧ (i:ℕ)+1=N) := by omega
  simp only [e1,e2]
  ring

/-- The angles `θ_k=kπ/N`. -/
def cosAngle (N : ℕ) (k : Fin N) : ℝ := (k:ℕ)*π/N

/-- The cosine vectors. -/
def cosVec (N : ℕ) (k : Fin N) : Fin N → ℝ := fun j => cos ((((j:ℕ):ℝ)+1/2)*cosAngle N k)

/-- The eigenvalues `-2cosθ_k` of `P`. -/
def pathEig (N : ℕ) (k : Fin N) : ℝ := -2*cos (cosAngle N k)

theorem cosAngle_mem (k : Fin N) : cosAngle N k ∈ Set.Ico 0 π := by
  have N0 : (0:ℝ)<N := by have := NeZero.ne N; positivity
  have hk : ((k:ℕ):ℝ)<N := by exact_mod_cast k.isLt
  unfold cosAngle
  constructor
  · positivity
  · rw [div_lt_iff₀ N0]; nlinarith [pi_pos]

theorem cosAngle_eq (k : Fin N) : (N:ℝ)*cosAngle N k=((k:ℕ):ℤ)*π := by
  have N0 : (N:ℝ) ≠ 0 := by have := NeZero.ne N; exact_mod_cast this
  unfold cosAngle; push_cast; field_simp

theorem pathEig_injective : Function.Injective (pathEig N) := by
  intro k l h
  unfold pathEig at h
  have hc : cos (cosAngle N k)=cos (cosAngle N l) := by linarith
  have := injOn_cos ⟨(cosAngle_mem k).1,(cosAngle_mem k).2.le⟩ ⟨(cosAngle_mem l).1,(cosAngle_mem l).2.le⟩ hc
  have N0 : (N:ℝ) ≠ 0 := by have := NeZero.ne N; exact_mod_cast this
  unfold cosAngle at this
  field_simp at this
  exact Fin.ext (by exact_mod_cast this)

theorem cosVec_ne_zero (k : Fin N) : cosVec N k ≠ 0 := by
  intro h
  have := congrFun h ⟨0,Nat.pos_of_ne_zero (NeZero.ne N)⟩
  simp only [cosVec,Pi.zero_apply,Nat.cast_zero,zero_add] at this
  have m := cosAngle_mem k
  have : 0<cos (1/2*cosAngle N k) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos,m.1],by nlinarith [m.2]⟩
  linarith

theorem path_hasEigenvector (k : Fin N) :
    Module.End.HasEigenvector (toLin' (pathMatrix N)) (pathEig N k) (cosVec N k) := by
  refine ⟨?_,cosVec_ne_zero k⟩
  rw [Module.End.mem_eigenspace_iff,toLin'_apply]
  have := path_cos_eigen (N:=N) (cosAngle_eq k)
  exact this

theorem cosVec_linearIndependent : LinearIndependent ℝ (cosVec N) :=
  Module.End.eigenvectors_linearIndependent' _ _ pathEig_injective _ path_hasEigenvector

theorem cosVec_span : Submodule.span ℝ (Set.range (cosVec N))=⊤ := by
  have h := linearIndependent_iff_card_eq_finrank_span.1 (cosVec_linearIndependent (N:=N))
  apply Submodule.eq_top_of_finrank_eq
  change Set.finrank ℝ (Set.range (cosVec N))=_
  rw [← h]; simp

/-- **The spectrum of `P` is `{-2cosθ_k}`.** -/
theorem path_spectrum {μ : ℝ} (hμ : μ ∈ spectrum ℝ (pathMatrix N)) : ∃ k,pathEig N k=μ := by
  by_contra hne
  push_neg at hne
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  let e : Option (Fin N) → ℝ := fun o => o.elim μ (pathEig N)
  have he : Function.Injective e := by
    rintro (_|k) (_|l) h <;> simp only [e,Option.elim] at h
    · rfl
    · exact absurd h.symm (hne l)
    · exact absurd h (hne k)
    · rw [pathEig_injective h]
  have li := Module.End.eigenvectors_linearIndependent' (toLin' (pathMatrix N)) e he
    (fun o => o.elim v (cosVec N)) (by rintro (_|k); exacts [hv,path_hasEigenvector k])
  have := li.fintype_card_le_finrank
  simp at this

/-- **The reflected periodization is the functional calculus of `P`**:
`R=cfc f P` whenever `f(-2cosθ_k)=F(θ_k)`. -/
theorem reflMat_cfc {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (heven : ∀ m,c (-m)=c m)
    {f : ℝ → ℝ} (hf : ∀ k : Fin N,f (pathEig N k)=symbolOf c (cosAngle N k)) :
    reflMat c N=cfc f (pathMatrix N) := by
  classical
  set p := Lagrange.interpolate univ (pathEig N) (fun k => f (pathEig N k))
  have hp (k : Fin N) : p.eval (pathEig N k)=f (pathEig N k) :=
    Lagrange.eval_interpolate_at_node _ (pathEig_injective.injOn) (mem_univ k)
  have hcfc : cfc f (pathMatrix N)=aeval (pathMatrix N) p := by
    rw [← cfc_polynomial p (pathMatrix N) pathMatrix_selfAdjoint]
    refine cfc_congr fun μ hμ => ?_
    obtain ⟨k,rfl⟩ := path_spectrum hμ
    exact (hp k).symm
  rw [hcfc]
  apply Matrix.toLin'.injective
  refine LinearMap.ext_on_range cosVec_span fun k => ?_
  have e1 : toLin' (aeval (pathMatrix N) p) (cosVec N k)=p.eval (pathEig N k) • cosVec N k := by
    have := Module.End.aeval_apply_of_hasEigenvector (p:=p) (path_hasEigenvector k)
    rw [← this]
    have h : Matrix.toLinAlgEquiv' (aeval (pathMatrix N) p)=aeval (Matrix.toLinAlgEquiv' (pathMatrix N)) p :=
      (aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin N → ℝ))
        (pathMatrix N) p).symm
    exact congrFun (congrArg DFunLike.coe h) (cosVec N k)
  rw [e1,hp,hf,toLin'_apply]
  funext i
  have := reflMat_eigen hc heven (cosAngle_eq k) i
  simpa [cosVec,Matrix.mulVec,dotProduct] using this

end
end SlabHeat3D
