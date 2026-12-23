import SlabHeat3D.M4ReadOne

/-!
# M4, le:gr-shift: Duhamel comparison of two finite flows

growing.tex, le:gr-shift: "the generators differ by `O(ε)` and the propagations,
which are contractions, by `Ctε` by Duhamel"; "For `t≤2H` use Duhamel for the
cut bonds."

For a dissipative `A` (`A+Aᵀ=-2Γ`, `Γ≥0`, so `e^{tA}` is a contraction for
`t≥0`) and any `B`, `e^{tA}v-e^{tB}v=∫_0^te^{(t-s)A}(A-B)e^{sB}v\,ds`; in the
form used here: if `|(B-A)e^{sB}v|≤K` on `[0,t]` then `|e^{tA}v-e^{tB}v|≤Kt`
(Euclidean norms). The flow is also written as a matrix (`mflow_mulVec`).
-/

namespace SlabHeat3D.FiniteMin
open Matrix Finset Set
set_option linter.unusedSectionVars false

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The Euclidean norm of a vector. -/
noncomputable abbrev en (v : σ → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ σ)‖

theorem en_sq (v : σ → ℝ) : en v^2=v ⬝ᵥ v := by
  rw [en,EuclideanSpace.norm_sq_eq]
  simp [dotProduct,sq]

theorem en_le_of_dot {v w : σ → ℝ} (h : v ⬝ᵥ v ≤ w ⬝ᵥ w) : en v ≤ en w := by
  rw [← en_sq,← en_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem en_sub (v w : σ → ℝ) : en (v-w) ≤ en v+en w := by
  unfold en; rw [WithLp.toLp_sub]; exact norm_sub_le _ _

theorem en_add (v w : σ → ℝ) : en (v+w) ≤ en v+en w := by
  unfold en; rw [WithLp.toLp_add]; exact norm_add_le _ _

theorem en_smul (c : ℝ) (v : σ → ℝ) : en (c • v)=abs c*en v := by
  unfold en; rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs]

theorem en_sum {ι : Type*} (S : Finset ι) (v : ι → σ → ℝ) : en (∑ i ∈ S,v i) ≤ ∑ i ∈ S,en (v i) := by
  unfold en
  rw [show (WithLp.toLp 2 (∑ i ∈ S,v i) : EuclideanSpace ℝ σ)=∑ i ∈ S,WithLp.toLp 2 (v i) by
    simp [WithLp.toLp_sum]]
  exact norm_sum_le _ _

/-- Contraction of a dissipative flow in the Euclidean norm. -/
theorem en_mflow_le (A : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    {t : ℝ} (ht : 0 ≤ t) (c : σ → ℝ) : en (mflow A t c) ≤ en c :=
  en_le_of_dot (mflow_contract A γ hA hγ ht c)

/-- **Duhamel**: if `A` is dissipative and `|(B-A)e^{sB}v|≤K` for `s∈[0,t]`,
then `|e^{tA}v-e^{tB}v|≤Kt`. -/
theorem duhamel_mflow (A B : Matrix σ σ ℝ) (γ : σ → ℝ) (hA : A+Aᵀ=-2 • diagonal γ) (hγ : ∀ x,0 ≤ γ x)
    {t : ℝ} (ht : 0 ≤ t) (v : σ → ℝ) {K : ℝ}
    (hK : ∀ s ∈ Icc 0 t,en ((B-A) *ᵥ mflow B s v) ≤ K) :
    en (mflow A t v-mflow B t v) ≤ K*t := by
  set φ : (σ → ℝ) →L[ℝ] EuclideanSpace ℝ σ := (EuclideanSpace.equiv σ ℝ).symm.toContinuousLinearMap
  have hφ : ∀ u,φ u=WithLp.toLp 2 u := fun u => rfl
  let h : ℝ → σ → ℝ := fun s => mflow A (-s) (mflow B s v)
  let f : ℝ → EuclideanSpace ℝ σ := fun s => φ (mflow A t (h s))
  have hd : ∀ s,HasDerivAt f (φ (mflow A t (mflow A (-s) ((B-A) *ᵥ mflow B s v)))) s := by
    intro s
    have d1 : HasDerivAt h (-(mflow A (-s) (A *ᵥ mflow B s v))+mflow A (-s) (B *ᵥ mflow B s v)) s := by
      have c := (hasDerivAt_exp_smul_const (𝕂:=ℝ) A.mulVecLin.toContinuousLinearMap (-s)).scomp s (hasDerivAt_neg s)
      have e := c.clm_apply (mflow_deriv B v s)
      convert e using 1
      simp only [Function.comp_def,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
        LinearMap.coe_toContinuousLinearMap',Matrix.mulVecLin_apply,mflow]
      have hn : ∀ r : ℝ,(-r) • A.mulVecLin.toContinuousLinearMap=-(r • A.mulVecLin.toContinuousLinearMap) :=
        fun r => by ext w x; simp
      rw [hn,neg_one_smul]
    have d2 := (φ.comp (mflow A t)).hasFDerivAt.comp_hasDerivAt s d1
    convert d2 using 1
    simp only [ContinuousLinearMap.comp_apply,sub_mulVec,map_sub,map_add,map_neg]
    abel
  have bound : ∀ s ∈ Ico (0:ℝ) t,‖φ (mflow A t (mflow A (-s) ((B-A) *ᵥ mflow B s v)))‖ ≤ K := by
    intro s hs
    have e : mflow A t (mflow A (-s) ((B-A) *ᵥ mflow B s v))=mflow A (t+-s) ((B-A) *ᵥ mflow B s v) :=
      (mflow_add A t (-s) _).symm
    rw [hφ,e]
    exact (en_mflow_le A γ hA hγ (by linarith [hs.2]) _).trans (hK s ⟨hs.1,hs.2.le⟩)
  have mv := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=0) (b:=t)
    (fun s _ => (hd s).hasDerivWithinAt) bound t ⟨ht,le_rfl⟩
  have f0 : f 0=φ (mflow A t v) := by simp [f,h,mflow_zero]
  have ft : f t=φ (mflow B t v) := by
    simp only [f,h]
    rw [← mflow_add A t (-t),add_neg_cancel,mflow_zero]
  rw [f0,ft,norm_sub_rev,← map_sub,sub_zero] at mv
  rw [en,← hφ]; exact mv

/-- The flow as a matrix. -/
theorem mflow_mulVec (A : Matrix σ σ ℝ) (t : ℝ) (v : σ → ℝ) :
    mflow A t v=(fun b c => mflow A t (Pi.single c 1) b) *ᵥ v := by
  have hv : v=∑ c,v c • (Pi.single c (1:ℝ) : σ → ℝ) := by
    ext x; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  ext b
  simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]

end SlabHeat3D.FiniteMin
