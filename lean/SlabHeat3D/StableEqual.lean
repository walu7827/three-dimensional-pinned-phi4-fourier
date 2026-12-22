import SlabHeat3D.StableHartree
import SlabHeat3D.FibreOutput

/-! # M3, the proof of (stable): the equality case in exact coordinates

Paper (technical.tex): "The equality case of Lemma le:return-positive now
gives three conclusions. … and `‖P_dif M_G d‖=o(1)` for the
opposite-polarization projection." The equation of `u` is in the exact
energy coordinates, the lemma in the Hartree ones. With `v=P_{V_s}Ed`,
`‖Ed‖²=⟨d,v⟩=⟨Φy,Ψv⟩/2`; `v` is of opposite polarization in the exact
coordinates, and the chart `diag(A,1)` moves it off this polarization only
by `O(‖A-1‖)`, `‖A-1‖≤‖√H_ex-√H_*‖≤‖H_ex-H_*‖=O(ε)`.
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset MeasureTheory Real
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### `‖√X-√Y‖≤‖X-Y‖` -/

section roots
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A symmetric matrix with spectrum in `[-c,c]` has norm at most `c`. -/
theorem sa_norm_le {Z : Matrix ι ι ℝ} (hZ : Zᵀ=Z) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ spectrum ℝ Z,|x| ≤ c) : ‖Z‖ ≤ c := by
  have H : IsSelfAdjoint Z := by
    show star Z=Z
    rw [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,hZ]
  have hzz : Z*Z ≤ algebraMap ℝ (Matrix ι ι ℝ) (c^2) := by
    have e : cfc (fun x : ℝ => x*x) Z=Z*Z := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Z,cfc_id' ℝ Z]
    rw [← e]
    apply (cfc_le_algebraMap_iff _ _ Z (by fun_prop) H).mpr
    intro x hx
    rw [← sq]
    exact sq_le_sq.mpr ((h x hx).trans (le_abs_self _))
  refine mat_norm_le_of _ hc fun x => ?_
  have q := (Matrix.le_iff.mp hzz).dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Algebra.algebraMap_eq_smul_one,
    smul_mulVec,one_mulVec,dotProduct_smul,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hZ] at q
  simp only [sq,dotProduct,smul_eq_mul,Finset.mul_sum] at q ⊢
  exact q

/-- **`‖R-U‖≤‖R²-U²‖`** for symmetric `R≥0`, `U≥1`: an eigenvector `v` of
`Z=R-U` gives `λ(⟨v,Rv⟩+⟨v,Uv⟩)=⟨v,(R²-U²)v⟩`, since `R²-U²=RZ+ZU`. -/
theorem root_sub_le {R U : Matrix ι ι ℝ} (hR : Rᵀ=R) (hU : Uᵀ=U)
    (hR0 : ∀ v : ι → ℝ,0 ≤ v ⬝ᵥ (R *ᵥ v)) (hU1 : ∀ v : ι → ℝ,v ⬝ᵥ v ≤ v ⬝ᵥ (U *ᵥ v)) :
    ‖R-U‖ ≤ ‖R*R-U*U‖ := by
  set c := ‖R*R-U*U‖
  have hZ : (R-U)ᵀ=R-U := by rw [transpose_sub,hR,hU]
  refine sa_norm_le hZ (norm_nonneg _) fun x hx => ?_
  have hd : (algebraMap ℝ (Matrix ι ι ℝ) x-(R-U)).det=0 := by
    rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not] at hx; exact hx
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hZv : (R-U) *ᵥ v=x • v := by
    rw [sub_mulVec,Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,sub_eq_zero] at hv
    exact hv.symm
  have split : R*R-U*U=R*(R-U)+(R-U)*U := by simp only [Matrix.mul_sub,Matrix.sub_mul]; abel
  have t1 : v ⬝ᵥ ((R*(R-U)) *ᵥ v)=x*(v ⬝ᵥ (R *ᵥ v)) := by
    rw [← mulVec_mulVec,hZv,mulVec_smul,dotProduct_smul,smul_eq_mul]
  have t2 : v ⬝ᵥ (((R-U)*U) *ᵥ v)=x*(v ⬝ᵥ (U *ᵥ v)) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hZ,hZv,smul_dotProduct,smul_eq_mul]
  have key : v ⬝ᵥ ((R*R-U*U) *ᵥ v)=x*(v ⬝ᵥ (R *ᵥ v)+v ⬝ᵥ (U *ᵥ v)) := by
    rw [split,add_mulVec,dotProduct_add,t1,t2]; ring
  set S := v ⬝ᵥ v
  have S0 : 0<S := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
    simp only [S,dotProduct]
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  -- Cauchy–Schwarz
  have cs : (v ⬝ᵥ ((R*R-U*U) *ᵥ v))^2 ≤ c^2*S^2 := by
    have h1 : (v ⬝ᵥ ((R*R-U*U) *ᵥ v))^2 ≤ (∑ i,v i^2)*(∑ i,((R*R-U*U) *ᵥ v) i^2) := by
      simp only [dotProduct]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    have h2 := mulVec_sq_le (R*R-U*U) v
    have hS : (∑ i,v i^2)=S := by simp only [S,dotProduct,sq]
    rw [hS] at h1 h2
    calc _ ≤ S*(c^2*S) := h1.trans (mul_le_mul_of_nonneg_left h2 S0.le)
      _ = c^2*S^2 := by ring
  rw [key] at cs
  have T : S ≤ v ⬝ᵥ (R *ᵥ v)+v ⬝ᵥ (U *ᵥ v) := by linarith [hR0 v,hU1 v]
  have x2 : x^2*S^2 ≤ c^2*S^2 := by
    calc x^2*S^2 ≤ x^2*(v ⬝ᵥ (R *ᵥ v)+v ⬝ᵥ (U *ᵥ v))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S0.le T 2) (sq_nonneg _)
      _ = (x*(v ⬝ᵥ (R *ᵥ v)+v ⬝ᵥ (U *ᵥ v)))^2 := by ring
      _ ≤ _ := cs
  have := le_of_mul_le_mul_right x2 (by positivity)
  exact (pow_le_pow_iff_left₀ (abs_nonneg x) (norm_nonneg _) two_ne_zero).mp (by rw [sq_abs]; exact this)

end roots

section chart
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

theorem energyRoot_nonneg (v : Site n M → ℝ) : 0 ≤ v ⬝ᵥ (energyRoot n M ε *ᵥ v) := by
  have h : 0 ≤ energyRoot n M ε := cfc_nonneg fun x _ => Real.sqrt_nonneg x
  have := (Matrix.nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg v
  rwa [star_trivial] at this

theorem hroot_ge_one (v : Site n M → ℝ) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (hartreeEnergyRoot n M one_pos zero_le_one hε hs *ᵥ v) := by
  have H := (physical_Hartree_posDef (n:=n) (M:=M) one_pos zero_le_one hε hs).isHermitian.isSelfAdjoint
  have h : algebraMap ℝ (Matrix (Site n M) (Site n M) ℝ) 1 ≤ hartreeEnergyRoot n M one_pos zero_le_one hε hs := by
    rw [hroot_cfc hε hs]
    refine (algebraMap_le_cfc_iff _ _ _ (by fun_prop) H).mpr fun x hx => ?_
    have := (spectrum192 one_pos hε hs hx).1
    rw [Real.one_le_sqrt]; simpa using this
  have := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,map_one,one_mulVec] at this
  exact this

/-- **`‖A-1‖≤εD`** for the chart `A=RU^{-1}`. -/
theorem chartA_sub_one (hsm : ε*n3W 1 1 ≤ 1/2) :
    ‖chartA (n:=n) (M:=M) hε hs-1‖ ≤ ε*hexD := by
  set U := hartreeEnergyRoot n M one_pos zero_le_one hε hs
  have hU : Uᵀ=U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_energy_root_posDef (n:=n) (M:=M) one_pos zero_le_one hε hs).isHermitian.eq
  have e : chartA (n:=n) (M:=M) hε hs-1=(energyRoot n M ε-U)*U⁻¹ := by
    unfold chartA
    rw [Matrix.sub_mul,(physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).2.1]
  have r := root_sub_le (energyRoot_symm ε) hU energyRoot_nonneg (hroot_ge_one hε hs)
  rw [energyRoot_mul_self hε,physical_energy_root_square one_pos zero_le_one hε hs] at r
  rw [e]
  calc ‖(energyRoot n M ε-U)*U⁻¹‖ ≤ ‖energyRoot n M ε-U‖*‖U⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (ε*hexD)*1 := mul_le_mul (r.trans (exact_hartree_diff hε hs hsm)) (hartree_inv_norm hε hs)
        (norm_nonneg _) (mul_nonneg hε hexD_nonneg)
    _ = _ := mul_one _

end chart

/-! ### The sector projection keeps opposite polarization -/

/-- A symmetric operator that preserves `K` commutes with the projection. -/
theorem proj_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (T : E →ₗ[ℝ] E) (hT : ∀ x y,⟪T x,y⟫_ℝ=⟪x,T y⟫_ℝ)
    (hK : ∀ x ∈ K,T x ∈ K) (x : E) : K.starProjection (T x)=T (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hK _ (K.starProjection_apply_mem x)) fun w hw => ?_
  rw [← map_sub,hT]
  exact K.starProjection_inner_eq_zero x _ (hK w hw)

section opp
variable {n M : ℕ} [NeZero M]

theorem oppPart_add (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (Y+Y')=oppPart Y+oppPart Y' := by
  ext a b; cases a <;> cases b <;> simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem oppPart_sub (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (Y-Y')=oppPart Y-oppPart Y' := by
  ext a b; cases a <;> cases b <;> simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem oppPart_smul (c : ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (c • Y)=c • oppPart Y := by
  ext a b; cases a <;> cases b <;> simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem oppPart_neg (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (-Y)=-oppPart Y := by
  ext a b; cases a <;> cases b <;> simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem oppPart_transpose (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart Yᵀ=(oppPart Y)ᵀ := by
  ext a b; cases a <;> cases b <;> simp [oppPart,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem oppPart_perm (σ : Site n M ≃ Site n M) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm)=
      (oppPart Y).submatrix (coordPerm σ).symm (coordPerm σ).symm := by
  ext a b; cases a <;> cases b <;>
    simp [oppPart,symPart,rotPart,coordPerm,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂]

theorem frob_oppPart (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    frob (oppPart Y) Y'=frob Y (oppPart Y') := by
  simp only [frob,Fintype.sum_sum_type,oppPart,symPart,rotPart,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.neg_apply,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂,Matrix.of_apply,smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

theorem sector_oppPart {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (h : SectorSym Y) :
    SectorSym (oppPart Y) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  exact ⟨by rw [← oppPart_transpose,h0],fun c => by rw [← oppPart_perm,h1 c],
    fun b => by rw [← oppPart_perm,h2 b],by rw [← oppPart_perm,h3,oppPart_neg]⟩

/-- The opposite-polarization projection on the coefficient space. -/
def oppQ : QSpace n M →ₗ[ℝ] QSpace n M where
  toFun v := ofMat (oppPart (toMat v))
  map_add' v w := toMat_inj (oppPart_add (toMat v) (toMat w))
  map_smul' c v := toMat_inj (oppPart_smul c (toMat v))

/-- **`P_{V_s}` keeps opposite polarization.** -/
theorem proj_opp {x : QSpace n M} (hx : oppPart (toMat x)=toMat x) :
    oppPart (toMat ((secSub (n:=n) (M:=M)).starProjection x))=toMat ((secSub (n:=n) (M:=M)).starProjection x) := by
  have hT : oppQ x=x := toMat_inj hx
  have := proj_commute (secSub (n:=n) (M:=M)) oppQ
    (fun a b => by rw [eu_inner_mat,eu_inner_mat]; exact frob_oppPart _ _)
    (fun a ha => sector_oppPart ha) x
  rw [hT] at this
  exact congrArg toMat this.symm

theorem upBlock_norm (Δ : Matrix (Site n M) (Site n M) ℝ) :
    ‖(fromBlocks Δ 0 0 0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤ ‖Δ‖ := by
  refine mat_norm_le_of _ (norm_nonneg _) fun x => ?_
  have e : (fromBlocks Δ 0 0 0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) *ᵥ x=
      Sum.elim (Δ *ᵥ (x ∘ Sum.inl)) (0 : Site n M → ℝ) := by
    simp [fromBlocks_mulVec]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Function.comp]
  have q := mulVec_sq_le Δ (x ∘ Sum.inl)
  simp only [Function.comp] at q
  have s2 : 0 ≤ ∑ i,x (Sum.inr i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have : (∑ i : Site n M,(0:ℝ)^2)=0 := by simp
  rw [this,add_zero]
  nlinarith [sq_nonneg ‖Δ‖]

/-- **The chart moves opposite polarization by `O(‖A-1‖)`.** -/
theorem same_conj_le (A : Matrix (Site n M) (Site n M) ℝ) (V : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (hV : oppPart V=V) :
    hsN (samePart ((chartMat A)ᵀ*V*chartMat A)) ≤ ‖A-1‖*(2+‖A‖)*hsN V := by
  set c := chartMat A
  set F := c-1
  have hF : ‖F‖ ≤ ‖A-1‖ := by
    have : F=fromBlocks (A-1) 0 0 0 := by
      ext i j; cases i <;> cases j <;> simp [F,c,chartMat,Matrix.one_apply]
    rw [this]; exact upBlock_norm _
  have hFT : ‖Fᵀ‖ ≤ ‖A-1‖ := by rw [transpose_norm192]; exact hF
  have hc : ‖c‖ ≤ 1+‖A‖ := chartMat_norm A
  have same_eq (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : samePart Y=Y-oppPart Y :=
    eq_sub_of_add_eq' (opp_add_same Y)
  have e : samePart (cᵀ*V*c)=samePart (Fᵀ*V*c+V*F) := by
    have : cᵀ*V*c=(Fᵀ*V*c+V*F)+V := by
      simp only [F,transpose_sub,transpose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]; abel
    rw [this,same_eq,same_eq,oppPart_add,hV]; abel
  rw [e]
  refine (same_le _).trans ((hsN_add _ _).trans ?_)
  have a0 : 0 ≤ ‖A-1‖ := norm_nonneg _
  have m1 : hsN (Fᵀ*V*c) ≤ ‖A-1‖*hsN V*(1+‖A‖) := by
    calc hsN (Fᵀ*V*c) ≤ hsN (Fᵀ*V)*‖c‖ := hsN_mul_right _ _
      _ ≤ (‖Fᵀ‖*hsN V)*‖c‖ := mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ (‖A-1‖*hsN V)*(1+‖A‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hFT (hsN_nonneg _)) hc (norm_nonneg _) (mul_nonneg a0 (hsN_nonneg _))
  have m2 : hsN (V*F) ≤ hsN V*‖A-1‖ :=
    (hsN_mul_right _ _).trans (mul_le_mul_of_nonneg_left hF (hsN_nonneg _))
  nlinarith [hsN_nonneg V]

theorem qtn_mul (X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    quadraticTensorNorm X*quadraticTensorNorm Y=
      2*(Real.sqrt (quadraticCoeffSq X)*Real.sqrt (quadraticCoeffSq Y)) := by
  simp only [quadraticTensorNorm,Real.sqrt_mul (Nat.cast_nonneg _)]
  have : Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)=2 := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_num
  calc _ = (Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ))*
      (Real.sqrt (quadraticCoeffSq X)*Real.sqrt (quadraticCoeffSq Y)) := by ring
    _ = _ := by rw [this]

end opp

/-! ### The pairing `⟨d,v⟩` in Hartree coordinates -/

/-- **`2⟨d,v⟩` against the opposite part of the Hartree coefficient of `v`**:
for sector vectors `y,v` with `v` of opposite polarization,
`2⟨d,v⟩=∫_0^n⟨Y_*,e^{tC₂}(V_*)°⟩dt+O(ε)‖y‖‖v‖`. -/
theorem return_pair {A : ℝ} (hA : 0 ≤ A) : ∃ ε1>0,∃ Q : ℝ,0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M],(n:ℝ) ≤ A*M →
    ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ ε1 → ∀ y v : QSpace n M,y ∈ secSub (n:=n) (M:=M) →
      v ∈ secSub (n:=n) (M:=M) → oppPart (toMat v)=toMat v →
      |2*⟪dVec (n:=n) (M:=M) hε hs y,v⟫_ℝ-∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M one_pos zero_le_one hε hs) t
          (toHartree hε hs (toMat y)) (oppPart (toHartree hε hs (toMat v)))| ≤ ε*(Q*(‖y‖*‖v‖)) := by
  obtain ⟨E,Cr,E0,-,Cr0,hr⟩ := slab_return_bound one_pos hA
  set K := Real.exp (2*gradeExponent 1 1*((2:ℕ)+1:ℝ)^4)
  have K0 : 0<K := Real.exp_pos _
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  have D0 := hexD_nonneg
  set W := stiffW 1 1
  refine ⟨min E (min (1/(2*n3W 1 1+1)) (1/(10*K))),lt_min E0 (lt_min (by positivity) (by positivity)),
    2*K*Cr*(1+2*W)^2+2*Cr*(1+2*W)*(hexD*(3+2*W)),by positivity,fun n M _ hnM ε hε hs hε1 y v hy hv hvo => ?_⟩
  have hεE : ε ≤ E := hε1.trans (min_le_left _ _)
  have hsm : ε*n3W 1 1 ≤ 1/2 := by
    have : ε ≤ 1/(2*n3W 1 1+1) := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : ε*K ≤ 1/10 := by
    have : ε ≤ 1/(10*K) := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε*K ≤ 1/(10*K)*K := mul_le_mul_of_nonneg_right this K0.le
      _ = 1/10 := by field_simp
  set C := toHartree hε hs (toMat y)
  set X := toHartree hε hs (toMat v)
  set D := physicalFourthReturn one_pos zero_le_one hε hs X
  have hCs : Cᵀ=C := hartree_coeff_symm hε hs hy
  have hCs' : ∀ a b,C a b=C b a := fun a b => by
    have := congrFun (congrFun hCs b) a; rw [transpose_apply] at this; exact this
  have hDs : ∀ a b,D a b=D b a := physical_fourth_return_symmetric one_pos zero_le_one hε hs X
  have hD : Dᵀ=D := by ext a b; exact hDs b a
  have g := o2_gram (n:=n) (M:=M) one_pos zero_le_one hε hs (Cexp:=2*gradeExponent 1 1) le_rfl small hCs hD
  have e1 : 2*⟪dVec (n:=n) (M:=M) hε hs y,v⟫_ℝ=∫ x,physicalO2 one_pos zero_le_one hε hs C x*
      physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε := by
    rw [dVec_inner hε hs y hv,← real_trial_inner one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C)
      (physicalO2_temperate one_pos zero_le_one hε hs D)]
    have : ⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs v⟫_ℝ=
        ⟪realTrial one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C),
          realTrial one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs D)⟫_ℝ := rfl
    rw [this]; ring
  set Ds := physicalFourthReturn one_pos zero_le_one hε hs (samePart X)
  have hsplit : D=physicalFourthReturn one_pos zero_le_one hε hs (oppPart X)+Ds := by
    simp only [D,Ds]
    rw [← physicalFourthReturn_add one_pos zero_le_one hε hs,opp_add_same]
  have e2 : 2*∑ a,∑ b,C a b*D a b=(∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M one_pos zero_le_one hε hs) t C (oppPart X))+
      quadraticTensorPair C Ds := by
    have p := physical_fourth_return_pairing one_pos zero_le_one hε hs C (oppPart X) hCs'
    unfold boardForm
    rw [← p]
    simp only [quadraticTensorPair,hsplit,Matrix.add_apply,mul_add,sum_add_distrib]
    norm_num
  -- the bounds
  have hA2 := chartA_norm (n:=n) (M:=M) hε hs hsm
  set a := ‖chartA (n:=n) (M:=M) hε hs‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have hsD := sqrt_dn_le hε hs Cr0 X (hr n M hnM ε hε hεE hs D X hDs)
  have hC : Real.sqrt (quadraticCoeffSq C) ≤ (1+2*W)*‖y‖ := by
    have h1 := hartree_coeff_norm hε hs y
    have : Real.sqrt (quadraticCoeffSq C)=hsN C := rfl
    rw [this]
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [← ha]; linarith) (norm_nonneg _))
  have hX : Real.sqrt (quadraticCoeffSq X) ≤ (1+2*W)*‖v‖ := by
    have h1 := hartree_coeff_norm hε hs v
    have : Real.sqrt (quadraticCoeffSq X)=hsN X := rfl
    rw [this]
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [← ha]; linarith) (norm_nonneg _))
  have hS : Real.sqrt (quadraticCoeffSq (samePart X)) ≤ ε*hexD*(3+2*W)*‖v‖ := by
    have : Real.sqrt (quadraticCoeffSq (samePart X))=hsN (samePart X) := rfl
    rw [this]
    have h1 := same_conj_le (chartA (n:=n) (M:=M) hε hs) (toMat v) hvo
    rw [← toHartree_eq] at h1
    have h2 := chartA_sub_one (n:=n) (M:=M) hε hs hsm
    have hv' : hsN (toMat v)=‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v),eu_norm_mat,Real.sqrt_sq (hsN_nonneg _)]
    rw [hv',← ha] at h1
    have a1 : a ≤ 1+2*W := by nlinarith [sq_nonneg (a-1)]
    refine h1.trans ?_
    have v0 : 0 ≤ ‖v‖ := norm_nonneg _
    have e0 : 0 ≤ ε*hexD := mul_nonneg hε D0
    calc ‖chartA (n:=n) (M:=M) hε hs-1‖*(2+a)*‖v‖ ≤ (ε*hexD)*(3+2*W)*‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 (by linarith) (by positivity) e0) v0
      _ = _ := by ring
  have r2 := hr n M hnM ε hε hεE hs C (samePart X) hCs'
  rw [qtn_mul] at r2
  rw [e1]
  have split : (∫ x,physicalO2 one_pos zero_le_one hε hs C x*physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε)-
      ∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M one_pos zero_le_one hε hs) t C (oppPart X)=
      ((∫ x,physicalO2 one_pos zero_le_one hε hs C x*physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε)-
        2*∑ a,∑ b,C a b*D a b)+quadraticTensorPair C Ds := by rw [e2]; ring
  rw [split]
  set sC := Real.sqrt (quadraticCoeffSq C)
  set sD := Real.sqrt (quadraticCoeffSq D)
  set sX := Real.sqrt (quadraticCoeffSq X)
  set sS := Real.sqrt (quadraticCoeffSq (samePart X))
  have sC0 : 0 ≤ sC := Real.sqrt_nonneg _
  have sD0 : 0 ≤ sD := Real.sqrt_nonneg _
  have sS0 : 0 ≤ sS := Real.sqrt_nonneg _
  have y0 : 0 ≤ ‖y‖ := norm_nonneg _
  have v0 : 0 ≤ ‖v‖ := norm_nonneg _
  have b1 : 2*(ε*K)*sC*sD ≤ 2*(ε*K)*((1+2*W)*‖y‖)*(Cr*((1+2*W)*‖v‖)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hC (by positivity)) (hsD.trans (mul_le_mul_of_nonneg_left hX Cr0.le))
      sD0 (by positivity)
  have b2 : Cr*(2*(sC*sS)) ≤ Cr*(2*(((1+2*W)*‖y‖)*(ε*hexD*(3+2*W)*‖v‖))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hC hS sS0 (by positivity)) zero_le_two) Cr0.le
  calc _ ≤ |(∫ x,physicalO2 one_pos zero_le_one hε hs C x*physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε)-
        2*∑ a,∑ b,C a b*D a b|+|quadraticTensorPair C Ds| := abs_add_le _ _
    _ ≤ 2*(ε*K)*sC*sD+Cr*(2*(sC*sS)) := add_le_add g r2
    _ ≤ 2*(ε*K)*((1+2*W)*‖y‖)*(Cr*((1+2*W)*‖v‖))+Cr*(2*(((1+2*W)*‖y‖)*(ε*hexD*(3+2*W)*‖v‖))) := add_le_add b1 b2
    _ = _ := by ring

/-! ### The equality case along the sequence -/

section seq
variable {m n : ℕ → ℕ} [∀ j,NeZero (m j)] {ε : ℕ → ℝ} (hε : ∀ k,0≤ε k) (hs : ∀ k,3*ε k<(1:ℝ)^4)

set_option maxHeartbeats 1000000 in
/-- **The equality case of le:return-positive for the output, in exact
coordinates**: if `⟨y,d⟩→0`, then `‖Ed‖→0` for any symmetric idempotent `E`
with opposite-polarization range. -/
theorem exact_eq (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) {A : ℝ} (hA : 0 ≤ A)
    (hnM : ∀ k,(n k:ℝ) ≤ A*m (n k)) (hε0 : Tendsto ε atTop (𝓝 0))
    (y : ∀ k,QSpace (n k) (m (n k))) (hy : ∀ k,‖y k‖=1) (hys : ∀ k,y k ∈ secSub (n:=n k) (M:=m (n k)))
    (hK : Tendsto (fun k => ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖) atTop (𝓝 0))
    (hB : Tendsto (fun k => ‖bStab (n:=n k) (M:=m (n k)) (y k)‖) atTop (𝓝 0))
    (E : ∀ k,QSpace (n k) (m (n k)) →L[ℝ] QSpace (n k) (m (n k)))
    (hEs : ∀ k x x',⟪E k x,x'⟫_ℝ=⟪x,E k x'⟫_ℝ) (hEi : ∀ k x,E k (E k x)=E k x)
    (hEo : ∀ k x,oppPart (toMat (E k x))=toMat (E k x))
    (h0 : Tendsto (fun k => ⟪y k,dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun k => ‖E k (dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k))‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨ε1,ε10,Q,Q0,hQ⟩ := return_exact hA
  obtain ⟨ε2,ε20,Q',Q'0,hQ'⟩ := return_pair hA
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  set W := stiffW 1 1
  set L := 2*(1+2*W)
  set θ := η/(2*(1+2*W))
  have θ0 : 0<θ := by positivity
  obtain ⟨κ,κ0,e,e0,τ,τ0,ev⟩ := return_output (m:=m) one_pos hm hA (b:=1+2*W) (by positivity) θ0
  have ev' := hn.eventually ev
  have hT : Tendsto (fun k => L*(‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖+2*‖bStab (n:=n k) (M:=m (n k)) (y k)‖)+
      2*(L*(ε k*hexD))) atTop (𝓝 0) := by
    have := ((hK.add (hB.const_mul 2)).const_mul L).add (((hε0.mul_const hexD).const_mul L).const_mul 2)
    simpa using this
  have hεQ : Tendsto (fun k => ε k*Q') atTop (𝓝 0) := by simpa using hε0.mul_const Q'
  have hR : Tendsto (fun k => 2*⟪y k,dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)⟫_ℝ+ε k*Q) atTop (𝓝 0) := by
    simpa using (h0.const_mul 2).add (hε0.mul_const Q)
  have small : ∀ᶠ k in atTop,ε k ≤ min (min ε1 ε2) (min e (1/(2*n3W 1 1+1))) :=
    hε0.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [ev',small,hT.eventually (Iio_mem_nhds τ0),hεQ.eventually (Iio_mem_nhds (half_pos hη)),
    hR.eventually (Iio_mem_nhds κ0)] with k h1 h2 h3 h4 h5
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hεk1 : ε k ≤ ε1 := h2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεk2 : ε k ≤ ε2 := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεke : ε k ≤ e := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm : ε k*n3W 1 1 ≤ 1/2 := by
    have : ε k ≤ 1/(2*n3W 1 1+1) := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε k*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA2 := chartA_norm (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
  set a := ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have c1 : (1+a)^2 ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
  have c2 : 1+a ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
  -- the hypotheses of le:return-positive on `Y_*`
  set C := toHartree (hε k) (hs k) (toMat (y k))
  have hC : hsN C ≤ 1+2*W := by
    refine (hartree_coeff_norm (hε k) (hs k) (y k)).trans ?_
    rw [hy k,mul_one,← ha]; linarith
  have hTL : hsN (twoLeg (hartreeEnergyRoot (n k) (m (n k)) one_pos zero_le_one (hε k) (hs k)) C) ≤ τ := by
    refine (twoLeg_hartree (hε k) (hs k) hsm (y k)).trans ?_
    have f := faceMap_le (hys k).1
    rw [hy k,mul_one,← ha]
    refine le_trans ?_ h3.le
    have hd : 0 ≤ ε k*hexD := mul_nonneg (hε k) hexD_nonneg
    have k0 : 0 ≤ ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖ := norm_nonneg _
    have f0 : 0 ≤ ‖faceMap (y k)‖ := norm_nonneg _
    exact add_le_add (mul_le_mul c1 (by linarith) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 hd) zero_le_two)
  have hRet : (∫ t in (0:ℝ)..(n k),boardForm (hartreeEnergyRoot (n k) (m (n k)) one_pos zero_le_one (hε k) (hs k)) t C C) ≤ κ := by
    have q := hQ (n k) (m (n k)) (hnM k) (hε k) (hs k) hεk1 (y k) (hys k)
    rw [hy k] at q
    have q2 := (abs_le.mp q).1
    simp only [one_pow,mul_one] at q2
    linarith
  have out := h1 (hnM k) (hε k) (hs k) C hεke hC hTL (hartree_coeff_symm (hε k) (hs k) (hys k))
    (hartree_coeff_shift (hε k) (hs k) (hys k)) hRet
  -- `‖Ed‖²=⟨d,v⟩`, `v=P_{V_s}Ed`
  set d := dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)
  set w := E k d
  set v := (secSub (n:=n k) (M:=m (n k))).starProjection w
  have hdm : d ∈ secSub (n:=n k) (M:=m (n k)) := dVec_mem (hε k) (hs k) (y k)
  have hvm : v ∈ secSub (n:=n k) (M:=m (n k)) := Submodule.starProjection_apply_mem _ _
  have hvo : oppPart (toMat v)=toMat v := proj_opp (hEo k d)
  have hvw : ‖v‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le _ _
  have ww : ‖w‖^2=⟪d,v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪w,w⟫_ℝ=⟪d,E k w⟫_ℝ := hEs k d w
      _ = ⟪d,w⟫_ℝ := by rw [hEi]
      _ = ⟪d,v⟫_ℝ := by rw [← real_inner_comm d v,proj_inner hdm,real_inner_comm]
  have X := (out (toHartree (hε k) (hs k) (toMat v)) (hartree_coeff_symm (hε k) (hs k) hvm)).2
  have hX : hsN (toHartree (hε k) (hs k) (toMat v)) ≤ (1+2*W)*‖v‖ :=
    (hartree_coeff_norm (hε k) (hs k) v).trans (mul_le_mul_of_nonneg_right (by rw [← ha]; linarith) (norm_nonneg _))
  have P := hQ' (n k) (m (n k)) (hnM k) (hε k) (hs k) hεk2 (y k) v (hys k) hvm hvo
  rw [hy k,one_mul] at P
  have P1 := (abs_le.mp P).2
  have X1 := (abs_le.mp X).2
  have v0 : 0 ≤ ‖v‖ := norm_nonneg _
  have w0 : 0 ≤ ‖w‖ := norm_nonneg _
  have tq : θ*((1+2*W)*‖v‖)=η/2*‖v‖ := by simp only [θ]; field_simp
  have b : 2*‖w‖^2 ≤ η*‖w‖ := by
    have e1 : 2*‖w‖^2 ≤ θ*hsN (toHartree (hε k) (hs k) (toMat v))+ε k*(Q'*‖v‖) := by rw [ww]; linarith
    have e2 : θ*hsN (toHartree (hε k) (hs k) (toMat v)) ≤ η/2*‖v‖ := by
      rw [← tq]; exact mul_le_mul_of_nonneg_left hX θ0.le
    have e3 : ε k*(Q'*‖v‖) ≤ η/2*‖v‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4.le v0
    have e4 : η/2*‖v‖+η/2*‖v‖ ≤ η*‖w‖ := by nlinarith
    linarith
  nlinarith

end seq

end
end SlabHeat3D.EulerSum
