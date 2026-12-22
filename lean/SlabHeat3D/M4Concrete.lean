import SlabHeat3D.M4Space
import SlabHeat3D.FiniteMinimization
import SlabHeat3D.TwoSlotRecord
import SlabHeat3D.StableFinal

/-!
# M4: the finite construction on the Gibbs polynomial space

Paper, technical.tex, "A growing-degree test and a finite minimization".
On `V_D` = Gibbs polynomials of degree `≤D` (`D=d_*`) we realize:

* the grades `Π_{2i}` from the chain `{deg≤2i}` (`chainP`),
* `𝒦` cut back to `V_D` (`kgV`; on degree `≤D-2` nothing is cut),
* `Π₂`, `K_e` and `K_e^{-1}` transported from `quadSpace`.
-/

namespace SlabHeat3D
open MeasureTheory Function SlabHeat3D.FiniteMin
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### Restriction of an operator to a finite-dimensional subspace -/

section restrict
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (V : Submodule ℝ H) [FiniteDimensional ℝ V] [CompleteSpace V]

/-- `T` restricted to an invariant finite-dimensional subspace. -/
def restrictV (T : H →L[ℝ] H) (hT : ∀ x ∈ V,T x ∈ V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ((T : H →ₗ[ℝ] H).restrict hT)

variable {V}

@[simp] theorem restrictV_apply (T : H →L[ℝ] H) (hT : ∀ x ∈ V,T x ∈ V) (x : V) :
    (restrictV V T hT x : H)=T x := rfl

theorem restrictV_adjoint {T : H →L[ℝ] H} (hT : ∀ x ∈ V,T x ∈ V)
    (hs : ∀ x y,⟪T x, y⟫_ℝ=⟪x, T y⟫_ℝ) : ContinuousLinearMap.adjoint (restrictV V T hT)=restrictV V T hT := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [Submodule.coe_inner,restrictV_apply]
  exact hs x y

theorem restrictV_norm_le {T : H →L[ℝ] H} (hT : ∀ x ∈ V,T x ∈ V) : ‖restrictV V T hT‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact T.le_opNorm (x : H)

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem norm_comp_proj_le {K : Submodule ℝ H} [K.HasOrthogonalProjection] (S : K →L[ℝ] K) (y : H) :
    ‖S (K.orthogonalProjection y)‖ ≤ ‖S‖*‖y‖ :=
  (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((K.orthogonalProjection).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjection_norm_le _))) (norm_nonneg _))

end restrict

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "Q2" => quadSpace (n:=n) (M:=M) hν hg hε hs

instance polySpace_complete (d : ℕ) : CompleteSpace (PS d) := FiniteDimensional.complete ℝ _

/-! ### The degree chain -/

theorem polySpace_mono {a b : ℕ} (h : a ≤ b) : PS (2*a) ≤ PS (2*b) := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (by simpa [Nat.mul_succ] using gibbs_polynomial_space_nested (n:=n) (M:=M) hν hg hε (2*b))

/-- `U_0=⊥`, `U_{i+1}=V_D∩{deg≤2i}`. -/
def degChain (D : ℕ) (i : ℕ) : Submodule ℝ (PS D) :=
  if i=0 then ⊥ else (PS (2*(i-1))).comap (PS D).subtype

theorem degChain_mono (D : ℕ) : Monotone (degChain (n:=n) (M:=M) hν hg hε D) := by
  intro a b h
  unfold degChain
  split_ifs with ha hb hb
  · exact le_rfl
  · exact bot_le
  · omega
  · exact Submodule.comap_mono (polySpace_mono hν hg hε (by omega))

theorem degChain_top (D : ℕ) : degChain (n:=n) (M:=M) hν hg hε (2*D) (D+1)=⊤ := by
  unfold degChain
  simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  rw [eq_top_iff]; intro x _; exact x.2

/-! ### `quadSpace` inside `V_D` -/

theorem quadSpace_le (D : ℕ) (hD : 1 ≤ D) : Q2 ≤ PS (2*D) := by
  rintro u ⟨C,rfl⟩
  have h := (physical_O2_exact_grade hν hg hε hs C.1).1
  exact polySpace_mono hν hg hε hD (real_trial_mem hν hg hε h)

/-- `Π₂` on `V_D`: the orthogonal projection onto `quadSpace`. -/
def pi2V (D : ℕ) (hD : 1 ≤ D) : PS (2*D) →L[ℝ] PS (2*D) :=
  restrictV _ (Q2).starProjection fun x _ => quadSpace_le hν hg hε hs D hD (Submodule.starProjection_apply_mem _ _)

/-- `K_e` on `V_D`, `ι K_e ρ` with `ρ` the projection onto `quadSpace`. -/
def keV (D : ℕ) (hD : 1 ≤ D) (T : Q2 →L[ℝ] Q2) : PS (2*D) →L[ℝ] PS (2*D) :=
  restrictV _ ((Q2).subtypeL.comp (T.comp (Q2).orthogonalProjection))
    fun x _ => quadSpace_le hν hg hε hs D hD (by simp)

local notation "PI2" => pi2V (n:=n) (M:=M) hν hg hε hs
local notation "KEV" => keV (n:=n) (M:=M) hν hg hε hs

theorem pi2V_idem (D : ℕ) (hD : 1 ≤ D) : (PI2 D hD).comp (PI2 D hD)=PI2 D hD := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  change (Q2).starProjection ((Q2).starProjection (x : H))=(Q2).starProjection (x : H)
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem (Q2) _)

theorem pi2V_adjoint (D : ℕ) (hD : 1 ≤ D) : ContinuousLinearMap.adjoint (PI2 D hD)=PI2 D hD :=
  restrictV_adjoint (T:=(Q2).starProjection) _ fun x y => Submodule.inner_starProjection_left_eq_right (Q2) x y

theorem pi2V_keV (D : ℕ) (hD : 1 ≤ D) (T : Q2 →L[ℝ] Q2) :
    (PI2 D hD).comp (KEV D hD T)=KEV D hD T := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  change (Q2).starProjection ((Q2).subtypeL (T ((Q2).orthogonalProjection (x : H))))=
    (Q2).subtypeL (T ((Q2).orthogonalProjection (x : H)))
  exact Submodule.starProjection_eq_self_iff.mpr (by simp)

/-- If `S` inverts `T` on `quadSpace`, `S_V` inverts `K_V` on `ran Π₂`. -/
theorem keV_inv (D : ℕ) (hD : 1 ≤ D) {T S : Q2 →L[ℝ] Q2} (hST : S.comp T=ContinuousLinearMap.id ℝ _)
    (v : PS (2*D)) (hv : PI2 D hD v=v) : KEV D hD S (KEV D hD T v)=v := by
  have hq : (v : H) ∈ Q2 := by
    rw [← hv]; simp only [pi2V,restrictV_apply]; exact Submodule.starProjection_apply_mem _ _
  apply Subtype.ext
  have e : (Q2).orthogonalProjection (v : H)=⟨v,hq⟩ := Submodule.orthogonalProjection_mem_subspace_eq_self ⟨_,hq⟩
  simp only [keV,restrictV_apply,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    Submodule.orthogonalProjection_mem_subspace_eq_self,e]
  have := congrArg (fun R => R (⟨v,hq⟩ : Q2)) hST
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at this
  rw [this]

theorem keV_norm_le (D : ℕ) (hD : 1 ≤ D) (S : Q2 →L[ℝ] Q2) : ‖KEV D hD S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x => ?_
  change ‖S ((Q2).orthogonalProjection (x : H))‖ ≤ ‖S‖*‖(x : H)‖
  exact norm_comp_proj_le S (x : H)

/-- `B` as an element of `V_D`. -/
def sourceV (D : ℕ) (hD : 1 ≤ D) : PS (2*D) :=
  ⟨sourceVec (n:=n) (M:=M) hν hg hε hs,quadSpace_le hν hg hε hs D hD (sourceVec hν hg hε hs).2⟩

local notation "BV" => sourceV (n:=n) (M:=M) hν hg hε hs

theorem keV_source (D : ℕ) (hD : 1 ≤ D) (S : Q2 →L[ℝ] Q2) :
    ‖KEV D hD S (BV D hD)‖=‖S (sourceVec hν hg hε hs)‖ := by
  have e : (Q2).orthogonalProjection ((sourceVec hν hg hε hs : Q2) : H)=sourceVec hν hg hε hs :=
    Submodule.orthogonalProjection_mem_subspace_eq_self _
  change ‖S ((Q2).orthogonalProjection ((sourceVec hν hg hε hs : Q2) : H))‖=_
  rw [e]

theorem pi2V_source (D : ℕ) (hD : 1 ≤ D) : PI2 D hD (BV D hD)=BV D hD := by
  apply Subtype.ext
  simp only [pi2V,restrictV_apply,sourceV]
  exact Submodule.starProjection_eq_self_iff.mpr (sourceVec hν hg hε hs).2

/-! ### `𝒦` cut back to `V_D` -/

/-- `𝒦` on `V_D`, followed by the orthogonal projection back onto `V_D`.
On degrees `≤D-2` nothing is cut (`kgV_low`). -/
def kgV (D : ℕ) : PS (2*D) →L[ℝ] PS (2*D) :=
  LinearMap.toContinuousLinearMap
    (((PS (2*D)).orthogonalProjection : H →L[ℝ] PS (2*D)).toLinearMap ∘ₗ (PS (2*D+2)).subtype ∘ₗ
      gibbsK (n:=n) (M:=M) hν hg hε (2*D))

theorem kgV_low (m : ℕ) {f : Ph → ℝ} (hf : Pol (2*m) f) :
    (kgV hν hg hε (m+1) ⟨realTrial hν hg hε hf.temperate,
      polySpace_mono hν hg hε (Nat.le_succ m) (real_trial_mem hν hg hε hf)⟩ : H)=
      realTrial hν hg hε (physical_transitK_degree ν g ε hf).temperate := by
  have hf2 : Pol (2*(m+1)) f := hf.pad
  have e := gibbsK_apply hν hg hε hf2
  have hmem : realTrial hν hg hε (physical_transitK_degree ν g ε hf).temperate ∈ PS (2*(m+1)) :=
    real_trial_mem hν hg hε (physical_transitK_degree ν g ε hf)
  change (((PS (2*(m+1))).orthogonalProjection
    (gibbsK hν hg hε (2*(m+1)) ⟨(physical_trial_L2 hν hg hε hf2.temperate).toLp f,⟨⟨f,hf2⟩,rfl⟩⟩ : H)) : H)=_
  rw [e]
  exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self
    (K:=PS (2*(m+1))) ⟨_,hmem⟩)

/-! ### Grades, weights and `W` on `V=V_{d_*}`, `d_*=2(m+1)` -/

/-- The grade `Π_{2i}` on `V_{2(m+1)}`, `i≤m+1`. -/
def grV (m : ℕ) (i : Fin (m+2)) : PS (2*(m+1)) →L[ℝ] PS (2*(m+1)) :=
  chainP (degChain hν hg hε (2*(m+1))) i

local notation "GR" => grV (n:=n) (M:=M) hν hg hε

theorem grV_idem (m : ℕ) (i : Fin (m+2)) : (GR m i).comp (GR m i)=GR m i :=
  chainP_idem (degChain_mono hν hg hε _) _

theorem grV_adj (m : ℕ) (i : Fin (m+2)) : ContinuousLinearMap.adjoint (GR m i)=GR m i :=
  chainP_adjoint _

theorem grV_orth (m : ℕ) (i j : Fin (m+2)) (h : i ≠ j) : (GR m i).comp (GR m j)=0 :=
  chainP_orth (degChain_mono hν hg hε _) _ _ (fun e => h (Fin.ext e))

theorem grV_sum (m : ℕ) : ∑ i,GR m i=1 :=
  chainP_sum (m+2) (by simp [degChain]) (degChain_top hν hg hε (m+1))

/-- `‖x‖_+=‖Λx‖`, `Λ=∑ e^{c i}Π_{2i}` (so `‖x‖_+^2=∑_j e^{cj}‖Π_jx‖^2`). -/
def lamV (m : ℕ) (c : ℝ) : PS (2*(m+1)) →L[ℝ] PS (2*(m+1)) :=
  gradeWeight (GR m) fun i => Real.exp (c*i)

/-- `‖x‖_-=‖Λ^{-1}x‖`. -/
def lamInvV (m : ℕ) (c : ℝ) : PS (2*(m+1)) →L[ℝ] PS (2*(m+1)) :=
  gradeWeight (GR m) fun i => (Real.exp (c*i))⁻¹

/-- `Π_W`, `W=⊕_{4≤j≤d_*-2}Ran Π_j`. -/
def projW (m : ℕ) : PS (2*(m+1)) →L[ℝ] PS (2*(m+1)) :=
  gradeProj (GR m) (Finset.univ.filter fun i : Fin (m+2) => 2 ≤ (i:ℕ) ∧ (i:ℕ) ≤ m)

local notation "LAM" => lamV (n:=n) (M:=M) hν hg hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) hν hg hε
local notation "PW" => projW (n:=n) (M:=M) hν hg hε
local notation "KG" => kgV (n:=n) (M:=M) hν hg hε

/-- Elements of `W` have degree `≤d_*-2`. -/
theorem projW_low (m : ℕ) (q : PS (2*(m+1))) (hq : PW m q=q) : (q : H) ∈ PS (2*m) := by
  have hQ : ∀ i : Fin (m+2),(i:ℕ) ≤ m → (chainQ (degChain hν hg hε (2*(m+1))) (m+1)).comp
      (GR m i)=GR m i := by
    intro i hi
    simp only [grV,chainP,ContinuousLinearMap.comp_sub,chainQ_comp (degChain_mono hν hg hε _)]
    rw [min_eq_right (by omega),min_eq_right (by omega)]
  have hop : (chainQ (degChain hν hg hε (2*(m+1))) (m+1)).comp (PW m)=PW m := by
    simp only [projW,gradeProj,ContinuousLinearMap.comp_finset_sum]
    exact Finset.sum_congr rfl fun i hi => hQ i (Finset.mem_filter.mp hi).2.2
  have h : chainQ (degChain hν hg hε (2*(m+1))) (m+1) q=q := by
    have := congrArg (fun T => T q) hop
    simp only [ContinuousLinearMap.comp_apply,hq] at this
    exact this
  have hm : chainQ (degChain hν hg hε (2*(m+1))) (m+1) q ∈ degChain hν hg hε (2*(m+1)) (m+1) :=
    Submodule.starProjection_apply_mem _ _
  rw [h] at hm
  simpa [degChain] using hm

/-- **Estimate (weak)** on one slab, with `d_*=2(m+1)`, `D_F=(𝒦-K_e)F`:
`|⟨x,D_F⟩|≤C₀‖F‖(δ‖x‖_-+‖Π_W𝒦^*x‖_-)` for quadratic `F` and every test `x`
of degree `≤d_*`. Here `𝒦^*` is the adjoint of `𝒦` cut back to `V_{d_*}`;
`Π_W𝒦^*x` is the same as with the uncut `𝒦`, because `𝒦W⊆V_{d_*}`. -/
def WeakAt (m : ℕ) (c δ C₀ : ℝ) : Prop :=
  ∀ F : PS (2*(m+1)),PI2 (m+1) (Nat.le_add_left 1 m) F=F → ∀ x : PS (2*(m+1)),
    |⟪x, KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m) (effectiveMatrix hν hg hε hs) F⟫_ℝ| ≤
      C₀*‖F‖*(δ*‖LAMI m c x‖+
        ‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖)

/-! ### From (weak) and (stable) to the trial polynomial -/

theorem gibbsNorm_realTrial {f : Ph → ℝ} (hf : HasTemperateGrowth f) :
    gibbsNorm ν g ε f=‖realTrial hν hg hε hf‖ := by
  rw [norm_eq_sqrt_real_inner,real_trial_inner hν hg hε hf hf,gibbsNorm]
  simp_rw [sq]

theorem residual_realTrial {f : Ph → ℝ} (hf : HasTemperateGrowth f) (hK : HasTemperateGrowth (transitK ν g ε f)) :
    realTrial hν hg hε (transit_trial_residual_temperate ν g ε hf)=
      realTrial hν hg hε (transit_source_temperate (n:=n) (M:=M))-realTrial hν hg hε hK := by
  have hR := (transit_source_temperate (n:=n) (M:=M)).add ((HasTemperateGrowth.const (-1:ℝ)).mul hK)
  have e : transitTrialResidual ν g ε f=transitSource+(fun _ => (-1:ℝ))*transitK ν g ε f := by
    funext x; simp only [transitTrialResidual,transitK,Pi.add_apply,Pi.mul_apply]; ring
  rw [real_trial_congr hν hg hε _ hR e,
    real_trial_add' hν hg hε (transit_source_temperate (n:=n) (M:=M)) ((HasTemperateGrowth.const (-1:ℝ)).mul hK),
    real_trial_smul' hν hg hε (-1) hK,neg_one_smul,sub_eq_add_neg]

/-- **(p) on one slab from (weak) and (stable)** (paper: construction of
`p_n=F+q_F`). With `S=K_e^{-1}`, `‖S‖,‖SB‖≤C₁`, and (weak) with constant
`C₀` and `δ` small, there is a polynomial `p` of degree `≤d_*-2` with
`‖p‖≤2C₁(1+2C₀)` and `‖B-𝒦p‖≤4C₀C₁δ`. -/
theorem poisson_slab (m : ℕ) (hm : 2 ≤ m) {c δ C₀ C₁ : ℝ} (hc : 0 ≤ c) (hδ : 0<δ) (hC₀ : 0 ≤ C₀)
    (hδs : δ*(4*C₀*C₁) ≤ 1) (S : Q2 →L[ℝ] Q2)
    (hSK : S.comp (effectiveMatrix hν hg hε hs)=ContinuousLinearMap.id ℝ _)
    (hS : ‖S‖ ≤ C₁) (hSB : ‖S (sourceVec hν hg hε hs)‖ ≤ C₁) (hweak : WeakAt (n:=n) (M:=M) hν hg hε hs m c δ C₀) :
    ∃ p : Ph → ℝ,Pol (2*m) p ∧ gibbsNorm ν g ε p ≤ 2*C₁*(1+2*C₀) ∧
      gibbsNorm ν g ε (transitTrialResidual ν g ε p) ≤ 4*C₀*C₁*δ := by
  have h1 : 1 ≤ m+1 := Nat.le_add_left 1 m
  have hgr := grV_idem (n:=n) (M:=M) hν hg hε m
  have hga := grV_adj (n:=n) (M:=M) hν hg hε m
  have hgo := grV_orth (n:=n) (M:=M) hν hg hε m
  have hgs := grV_sum (n:=n) (M:=M) hν hg hε m
  have hw : ∀ i : Fin (m+2),Real.exp (c*i) ≠ 0 := fun i => (Real.exp_pos _).ne'
  obtain ⟨F,q,z,hF,hq,hz,-,hn,hzn⟩ := poisson_construct (KG (m+1))
    (KEV (m+1) h1 (effectiveMatrix hν hg hε hs)) (KEV (m+1) h1 S) (PI2 (m+1) h1) (PW m)
    (LAM m c) (LAMI m c) (BV (m+1) h1)
    (pi2V_idem hν hg hε hs _ h1) (pi2V_adjoint hν hg hε hs _ h1)
    (gradeProj_idem hgr hgo _) (gradeProj_adjoint hga _) (gradeWeight_adjoint hga _)
    (gradeWeight_inv hgr hgo hgs _ hw) (gradeWeight_proj_comm hgr hgo _ _)
    (norm_le_gradeWeight hgr hga hgo hgs _ fun i => Real.one_le_exp (by positivity))
    (pi2V_keV hν hg hε hs _ h1 _) (fun v hv => keV_inv hν hg hε hs _ h1 hSK v hv) hC₀
    ((keV_norm_le hν hg hε hs _ h1 S).trans hS) ((keV_source hν hg hε hs _ h1 S).le.trans hSB)
    (pi2V_source hν hg hε hs _ h1) hδ hδs hweak
  -- `F+q` has degree `≤2m`
  have hFm : (F : H) ∈ PS (2*m) := by
    have : (F : H) ∈ Q2 := by
      rw [← hF]; exact Submodule.starProjection_apply_mem _ _
    exact quadSpace_le hν hg hε hs m (by omega) this
  have hmem : ((F+q : PS (2*(m+1))) : H) ∈ PS (2*m) :=
    (PS (2*m)).add_mem hFm (projW_low hν hg hε m q hq)
  obtain ⟨⟨f,hf⟩,hfe⟩ := hmem
  have hf' : Pol (2*m) f := hf
  have hFq : F+q=⟨realTrial hν hg hε hf'.temperate,
      polySpace_mono hν hg hε (Nat.le_succ m) (real_trial_mem hν hg hε hf')⟩ := Subtype.ext hfe.symm
  refine ⟨f,hf',?_,?_⟩
  · rw [gibbsNorm_realTrial hν hg hε hf'.temperate]
    have : ‖F+q‖=‖realTrial hν hg hε hf'.temperate‖ := by rw [hFq]; rfl
    rw [← this]; exact hn
  · rw [gibbsNorm_realTrial hν hg hε (transit_trial_residual_temperate ν g ε hf'.temperate),
      residual_realTrial hν hg hε hf'.temperate (physical_transitK_degree ν g ε hf').temperate,
      ← kgV_low hν hg hε m hf', ← hFq, ← sourceVec_val hν hg hε hs]
    have : ((BV (m+1) h1 : PS (2*(m+1))) : H)-(KG (m+1) (F+q) : H)=(z : H) := by
      rw [← hz]; rfl
    change ‖((BV (m+1) h1 : PS (2*(m+1))) : H)-(KG (m+1) (F+q) : H)‖ ≤ _
    rw [this]; exact hzn

/-! ### Along a sequence of slabs -/

open Filter Topology

/-- `d_*/2=⌈10k+1000log(2+log n)⌉`, with `k=cutDegree n`; we write `d_*=2(m+1)`. -/
def mStar (n : ℕ) : ℕ := ⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊-1

theorem mStar_ge (n : ℕ) : 2 ≤ mStar n := by
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h1 : Real.log 2 ≤ Real.log (2+Real.log n) := Real.log_le_log (by norm_num) (by linarith)
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
  have h3 : (3:ℝ) ≤ 10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n) := by
    have : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
    nlinarith
  have h4 : 3 ≤ ⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊ := by
    have := Nat.le_ceil (10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n))
    exact_mod_cast (show (3:ℝ) ≤ _ from h3.trans this)
  unfold mStar; omega

/-- **Estimate (weak)** along the sequences of (stable) (`ν=g=1`): for fixed
`b,c>0` and `C_ℓ`, for all large indices, (weak) holds on `V_{d_*}` with
`δ_n=e^{-bk}`. -/
def WeakEstimate (ℓ : ℝ) : Prop :=
  ∀ (nS MS : ℕ → ℕ) [∀ k, NeZero (MS k)] (εS : ℕ → ℝ) (a b : ℝ) (_ : 0<a)
    (_ : Tendsto nS atTop atTop)
    (_ : ∀ k, a*(nS k:ℝ) ≤ MS k ∧ (MS k:ℝ) ≤ b*nS k) (hε : ∀ k, 0 ≤ εS k)
    (_ : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)),
    ∃ bδ c C : ℝ,0<bδ ∧ 0<c ∧ ∀ᶠ k in atTop,∀ hs : 3*εS k<(1:ℝ)^4,
      WeakAt (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs (mStar (nS k)) c (cutError bδ (nS k)) C

theorem cutError_tendsto {b : ℝ} (hb : 0<b) : Tendsto (cutError b) atTop (𝓝 0) := by
  have wδ := cut_window_vanishes (β:=1/22) hb (by norm_num) (by norm_num)
  have sq : Tendsto (fun n => cutError b n^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) wδ
    have hw : 1 ≤ Real.exp (Real.log k^(1/22:ℝ)) :=
      Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
    nlinarith only [hw,sq_nonneg (cutError b k)]
  have h := sq.sqrt
  simp only [Real.sqrt_zero] at h
  exact h.congr fun k => Real.sqrt_sq (cutError_nonneg b _)

/-- **(p) from (stable) and (weak)** (paper: Estimate 4.1 (p), construction
`p_n=F+q_F`). Along the sequences of (stable), there are `b>0`, `C` and
temperate polynomial trials `p` with `‖p‖≤C` and `‖B-𝒦p‖≤Ce^{-bk}` for all
large indices: the fields `trial`, `temperate`, `norm_trial`,
`norm_residual` of `PoissonApproximation`. -/
theorem poisson_of_weak {ℓ : ℝ} (hst : StableEstimate ℓ) (hwk : WeakEstimate ℓ)
    (nS MS : ℕ → ℕ) [∀ k, NeZero (MS k)] (εS : ℕ → ℝ) (a b : ℝ) (ha : 0<a)
    (hn : Tendsto nS atTop atTop)
    (hab : ∀ k, a*(nS k:ℝ) ≤ MS k ∧ (MS k:ℝ) ≤ b*nS k) (hε : ∀ k, 0 ≤ εS k)
    (hℓ : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ bδ C : ℝ,0<bδ ∧ ∃ p : ∀ k,Phase (nS k) (MS k) → ℝ,(∀ k,HasTemperateGrowth (p k)) ∧
      ∀ᶠ k in atTop,gibbsNorm 1 1 (εS k) (p k) ≤ C ∧
        gibbsNorm 1 1 (εS k) (transitTrialResidual 1 1 (εS k) (p k)) ≤ C*cutError bδ (nS k) := by
  obtain ⟨C₁,hC₁⟩ := hst nS MS εS a b ha hn hab hε hℓ
  obtain ⟨bδ,c,C₀',hbδ,hc,hW⟩ := hwk nS MS εS a b ha hn hab hε hℓ
  set C₀ := max C₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  -- `3ε<1` and `δ(4C₀C₁)≤1` eventually
  have e0 : Tendsto εS atTop (𝓝 0) :=
    EulerSum.eps_zero (tendsto_natCast_atTop_atTop.comp hn) hε hℓ
  have es : ∀ᶠ k in atTop,3*εS k<(1:ℝ)^4 := by
    filter_upwards [e0.eventually (gt_mem_nhds (show (0:ℝ)<1/3 by norm_num))] with k hk
    linarith
  have d0 : Tendsto (fun k => cutError bδ (nS k)*(4*C₀*C₁)) atTop (𝓝 0) := by
    simpa using ((cutError_tendsto hbδ).comp hn).mul_const (4*C₀*C₁)
  have ds : ∀ᶠ k in atTop,cutError bδ (nS k)*(4*C₀*C₁) ≤ 1 :=
    d0.eventually (ge_mem_nhds (by norm_num))
  have good : ∀ᶠ k in atTop,∃ p : Phase (nS k) (MS k) → ℝ,HasTemperateGrowth p ∧
      gibbsNorm 1 1 (εS k) p ≤ 2*C₁*(1+2*C₀) ∧
      gibbsNorm 1 1 (εS k) (transitTrialResidual 1 1 (εS k) p) ≤ 4*C₀*C₁*cutError bδ (nS k) := by
    filter_upwards [hC₁,hW,es,ds] with k hk hw hs hd
    obtain ⟨S,-,hSK,hSn⟩ := hk hs
    have n1 := norm_nonneg S
    have n2 := norm_nonneg (S (sourceVec (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs))
    have hS : ‖S‖ ≤ C₁ := by linarith
    have hSB : ‖S (sourceVec (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs)‖ ≤ C₁ := by linarith
    have hw' : WeakAt (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs (mStar (nS k)) c
        (cutError bδ (nS k)) C₀ := by
      intro F hF x
      refine (hw hs F hF x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (norm_nonneg _)) ?_)
      exact add_nonneg (mul_nonneg (cutError_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)
    obtain ⟨p,hp,h1,h2⟩ := poisson_slab one_pos zero_le_one (hε k) hs (mStar (nS k)) (mStar_ge _)
      hc.le (Real.exp_pos _) hC₀ hd S hSK hS hSB hw'
    exact ⟨p,hp.temperate,h1,h2⟩
  classical
  let p : ∀ k,Phase (nS k) (MS k) → ℝ := fun k =>
    if h : ∃ p : Phase (nS k) (MS k) → ℝ,HasTemperateGrowth p ∧
      gibbsNorm 1 1 (εS k) p ≤ 2*C₁*(1+2*C₀) ∧
      gibbsNorm 1 1 (εS k) (transitTrialResidual 1 1 (εS k) p) ≤ 4*C₀*C₁*cutError bδ (nS k)
    then h.choose else 0
  refine ⟨bδ,max (2*C₁*(1+2*C₀)) (4*C₀*C₁),hbδ,p,fun k => ?_,?_⟩
  · by_cases h : ∃ p : Phase (nS k) (MS k) → ℝ,HasTemperateGrowth p ∧
      gibbsNorm 1 1 (εS k) p ≤ 2*C₁*(1+2*C₀) ∧
      gibbsNorm 1 1 (εS k) (transitTrialResidual 1 1 (εS k) p) ≤ 4*C₀*C₁*cutError bδ (nS k)
    · simp only [p,dif_pos h]; exact h.choose_spec.1
    · simp only [p,dif_neg h]; exact HasTemperateGrowth.const 0
  · filter_upwards [good] with k h
    simp only [p,dif_pos h]
    obtain ⟨-,h1,h2⟩ := h.choose_spec
    exact ⟨h1.trans (le_max_left _ _),h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (cutError_nonneg _ _))⟩

end
end SlabHeat3D
