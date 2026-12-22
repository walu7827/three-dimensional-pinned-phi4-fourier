import SlabHeat3D.StableEquation
import SlabHeat3D.InnerBand
import SlabHeat3D.GramO2

/-! # M3, the proof of (stable): the change to exact coordinates is bounded

Paper (technical.tex): "For the term of size `n` change to energy
coordinates of the exact stiffness `H_ex=(E_μ qq^T)^{-1}`." The change is
uniformly bounded: `‖Φ‖≤2(1+2W)` for the coefficient map `Φ` of
`StableEquation` (`phiMap_bound`), `W` the stiffness row bound. The
ingredients are `‖√H_ex‖²=‖H_ex‖≤2W` (Schur and the banded exact stiffness),
`‖U^{-1}‖≤1` for the Hartree root and the degree-two Gram bound
`‖O₂C‖²≤(2+2εr)‖C‖²`.
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### Frobenius norms under operator-norm bounded factors -/

section frobB

theorem frob_mul_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    (∑ a,∑ b,(A*Y) a b^2) ≤ ‖A‖^2*∑ a,∑ b,Y a b^2 := by
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a b => Y a b^2),Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  set x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (fun a => Y a b)
  have h := l2_opNorm_mulVec A x
  have e1 : ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ x)‖^2=∑ a,(A*Y) a b^2 := by
    rw [eu_norm_sq]; rfl
  have e2 : ‖x‖^2=∑ a,Y a b^2 := by rw [eu_norm_sq]; rfl
  rw [← e1,← e2,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem norm_transpose_real {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ‖Aᵀ‖=‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

theorem frob_mul_le_right {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (Y : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) :
    (∑ a,∑ b,(Y*A) a b^2) ≤ ‖A‖^2*∑ a,∑ b,Y a b^2 := by
  have e : ∀ a b,(Y*A) a b=(Aᵀ*Yᵀ) b a := fun a b => by
    rw [← transpose_mul,transpose_apply]
  have h := frob_mul_le Aᵀ Yᵀ
  rw [norm_transpose_real] at h
  simp only [transpose_apply] at h
  rw [Finset.sum_comm] at h
  rw [Finset.sum_comm (f := fun b a => Y a b^2)] at h
  simpa only [e] using h

/-- The squared Frobenius norm by blocks. -/
theorem qcs_blocks {I : Type} [Fintype I] (Y : Matrix (SlabCoord I) (SlabCoord I) ℝ) :
    quadraticCoeffSq Y=(∑ i,∑ j,Y.toBlocks₁₁ i j^2)+(∑ i,∑ j,Y.toBlocks₁₂ i j^2)+
      (∑ i,∑ j,Y.toBlocks₂₁ i j^2)+∑ i,∑ j,Y.toBlocks₂₂ i j^2 := by
  simp only [quadraticCoeffSq,Fintype.sum_sum_type,Finset.sum_add_distrib,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,
    toBlocks₂₂,of_apply]
  ring

variable {n M : ℕ} [NeZero M]

/-- `‖𝓡ᵀY𝓡‖_F≤(1+‖A‖²)‖Y‖_F` for the chart `𝓡=diag(A,1)`. -/
theorem chart_frob (A : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    quadraticCoeffSq ((chartMat A)ᵀ*Y*chartMat A) ≤ (1+‖A‖^2)^2*quadraticCoeffSq Y := by
  rw [chart_conj_blocks,qcs_blocks,qcs_blocks]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂]
  set a := ‖A‖^2
  have a0 : 0 ≤ a := sq_nonneg _
  have b1 : (∑ i,∑ j,(Aᵀ*Y.toBlocks₁₁*A) i j^2) ≤ a*(a*∑ i,∑ j,Y.toBlocks₁₁ i j^2) := by
    refine le_trans (frob_mul_le_right _ A) (mul_le_mul_of_nonneg_left ?_ a0)
    have := frob_mul_le Aᵀ Y.toBlocks₁₁
    rwa [norm_transpose_real] at this
  have b2 : (∑ i,∑ j,(Aᵀ*Y.toBlocks₁₂) i j^2) ≤ a*∑ i,∑ j,Y.toBlocks₁₂ i j^2 := by
    have := frob_mul_le Aᵀ Y.toBlocks₁₂
    rwa [norm_transpose_real] at this
  have b3 : (∑ i,∑ j,(Y.toBlocks₂₁*A) i j^2) ≤ a*∑ i,∑ j,Y.toBlocks₂₁ i j^2 := frob_mul_le_right _ A
  have s (Z : Matrix (Site n M) (Site n M) ℝ) : 0 ≤ ∑ i,∑ j,Z i j^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have := s Y.toBlocks₁₁; have := s Y.toBlocks₁₂; have := s Y.toBlocks₂₁; have := s Y.toBlocks₂₂
  nlinarith [mul_nonneg a0 (s Y.toBlocks₁₁),mul_nonneg a0 (s Y.toBlocks₁₂),mul_nonneg a0 (s Y.toBlocks₂₁),
    mul_nonneg (mul_nonneg a0 a0) (s Y.toBlocks₂₂),mul_nonneg a0 (s Y.toBlocks₂₂),
    mul_nonneg (mul_nonneg a0 a0) (s Y.toBlocks₁₂),mul_nonneg (mul_nonneg a0 a0) (s Y.toBlocks₂₁)]

/-- An operator norm bound from the quadratic inequality. -/
theorem mat_norm_le_of {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ,(∑ i,(A *ᵥ x) i^2) ≤ c^2*∑ i,x i^2) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have q := h (fun i => x i)
  have e1 : ‖toEuclideanCLM (n:=ι) (𝕜:=ℝ) A x‖^2=∑ i,(A *ᵥ fun i => x i) i^2 := by rw [eu_norm_sq]; rfl
  have e2 : ‖x‖^2=∑ i,x i^2 := eu_norm_sq x
  rw [← e1,← e2,← mul_pow] at q
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp q

end frobB

/-! ### The exact and the Hartree roots -/

section roots
variable {n M : ℕ} [NeZero M] {ε : ℝ}

/-- `‖√H_ex‖²=‖H_ex‖≤2W`. -/
theorem root_norm_sq (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) : ‖energyRoot n M ε‖^2 ≤ 2*stiffW 1 1 := by
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  have ha : 0 ≤ slabDecayRate 1 1 := (slab_decay_pos one_pos zero_le_one).le
  have hH : ‖exactStiffness n M 1 1 ε‖ ≤ 2*stiffW 1 1 := by
    refine schur_sym (exact_symm 1 1 ε) (by positivity) fun i => ?_
    refine le_trans ?_ (exact_stiffness_banded one_pos zero_le_one he hsm i).1
    unfold absRow
    refine sum_le_sum fun j _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg ha (by unfold slabDistance; positivity)
  have e : ‖energyRoot n M ε‖*‖energyRoot n M ε‖=‖exactStiffness n M 1 1 ε‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial,energyRoot_symm,
      energyRoot_mul_self he]
  rw [sq,e]; exact hH

/-- `‖U^{-1}‖≤1` for the Hartree root with `ν=1`. -/
theorem hartree_inv_norm (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4) :
    ‖(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹‖ ≤ 1 := by
  refine mat_norm_le_of _ zero_le_one fun x => ?_
  have := physical_energy_inverse_root_bound (n:=n) (M:=M) one_pos zero_le_one hε hs x
  simpa using this

end roots

/-! ### `Φ` is bounded -/

section phi
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

theorem energyQuadratic_transpose (U : Matrix (Site n M) (Site n M) ℝ)
    (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (x : Phase n M) :
    energyQuadratic U Cᵀ x=energyQuadratic U C x := by
  unfold energyQuadratic
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [transpose_apply]; ring

theorem phiMap_tMap (v : QSpace n M) : phiMap (n:=n) (M:=M) hε hs (tMap v)=phiMap (n:=n) (M:=M) hε hs v := by
  have e : toHartree hε hs (toMat (tMap v))=(toHartree hε hs (toMat v))ᵀ := by
    rw [toMat_tMap,toHartree,toHartree,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  show o2Lin one_pos zero_le_one hε hs (toHartree hε hs (toMat (tMap v)))=
    o2Lin one_pos zero_le_one hε hs (toHartree hε hs (toMat v))
  rw [e]
  exact real_trial_congr one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs _)
    (physicalO2_temperate one_pos zero_le_one hε hs _)
    (funext fun x => by simp only [physicalO2,centeredEnergyQuadratic,energyQuadratic_transpose])

theorem phiMap_symMap (v : QSpace n M) : phiMap (n:=n) (M:=M) hε hs (symMap v)=phiMap (n:=n) (M:=M) hε hs v := by
  have e : symMap v=(1/2:ℝ) • (v+tMap v) := rfl
  rw [e,map_smul,map_add,phiMap_tMap,← two_smul ℝ,smul_smul]; norm_num

theorem qcs_norm (v : QSpace n M) : quadraticCoeffSq (toMat v)=‖v‖^2 := by
  rw [eu_norm_sq,Fintype.sum_prod_type]; rfl

/-- **`‖Φ‖≤2(1+2W)`**, uniformly in `n,M` and small `ε`. -/
theorem phiMap_bound : ∃ ε1>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ ε1 →
    ‖phiMap (n:=n) (M:=M) hε hs‖ ≤ 2*(1+2*stiffW 1 1) := by
  set K := Real.exp (2*gradeExponent 1 1*((2:ℕ)+1:ℝ)^4)
  have K0 : 0<K := Real.exp_pos _
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  refine ⟨min (1/(2*n3W 1 1+1)) (1/(10*K)),lt_min (by positivity) (by positivity),fun n M _ ε hε hs hε1 => ?_⟩
  have hsm : ε*n3W 1 1 ≤ 1/2 := by
    have : ε ≤ 1/(2*n3W 1 1+1) := le_trans hε1 (min_le_left _ _)
    calc ε*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : ε*K ≤ 1/10 := by
    have : ε ≤ 1/(10*K) := le_trans hε1 (min_le_right _ _)
    calc ε*K ≤ 1/(10*K)*K := mul_le_mul_of_nonneg_right this K0.le
      _ = 1/10 := by field_simp
  -- the chart `A=RU^{-1}`
  set A := energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹
  have hA : ‖A‖^2 ≤ 2*stiffW 1 1 := by
    have h1 : ‖A‖ ≤ ‖energyRoot n M ε‖ := by
      calc ‖A‖ ≤ ‖energyRoot n M ε‖*‖(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹‖ := l2_opNorm_mul _ _
        _ ≤ ‖energyRoot n M ε‖*1 := mul_le_mul_of_nonneg_left (hartree_inv_norm hε hs) (norm_nonneg _)
        _ = _ := mul_one _
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) (root_norm_sq hε hsm)
  -- symmetric coefficients
  have symb : ∀ v : QSpace n M,(toMat v)ᵀ=toMat v →
      ‖phiMap (n:=n) (M:=M) hε hs v‖^2 ≤ (2*(1+2*stiffW 1 1))^2*‖v‖^2 := by
    intro v hv
    set C := toHartree hε hs (toMat v)
    have hC : Cᵀ=C := chart_conj_symm _ hv
    have g := o2_gram (n:=n) (M:=M) one_pos zero_le_one hε hs (Cexp:=2*gradeExponent 1 1) le_rfl small hC hC
    have e : ‖phiMap (n:=n) (M:=M) hε hs v‖^2=∫ x,physicalO2 one_pos zero_le_one hε hs C x*
        physicalO2 one_pos zero_le_one hε hs C x ∂gibbs n M 1 1 ε := by
      rw [← real_inner_self_eq_norm_sq]
      exact real_trial_inner one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C)
        (physicalO2_temperate one_pos zero_le_one hε hs C)
    have q0 : 0 ≤ quadraticCoeffSq C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hq : Real.sqrt (quadraticCoeffSq C)*Real.sqrt (quadraticCoeffSq C)=quadraticCoeffSq C :=
      Real.mul_self_sqrt q0
    have e2 : (∑ a,∑ b,C a b*C a b)=quadraticCoeffSq C := by
      simp only [quadraticCoeffSq,sq]
    rw [mul_assoc,hq,e2] at g
    have g' : ‖phiMap (n:=n) (M:=M) hε hs v‖^2 ≤ 3*quadraticCoeffSq C := by
      rw [e]; have := (abs_le.mp g).2; nlinarith
    have hc := chart_frob A (toMat v)
    rw [qcs_norm] at hc
    calc ‖phiMap (n:=n) (M:=M) hε hs v‖^2 ≤ 3*quadraticCoeffSq C := g'
      _ ≤ 3*((1+‖A‖^2)^2*‖v‖^2) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ (2*(1+2*stiffW 1 1))^2*‖v‖^2 := by
        have : (1+‖A‖^2)^2 ≤ (1+2*stiffW 1 1)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [sq_nonneg ‖v‖,sq_nonneg (1+2*stiffW 1 1)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [← phiMap_symMap]
  have hsv : (toMat (symMap v))ᵀ=toMat (symMap v) := by
    rw [toMat_symMap,transpose_smul,transpose_add,transpose_transpose,add_comm]
  have b := symb _ hsv
  have b' : ‖phiMap (n:=n) (M:=M) hε hs (symMap v)‖ ≤ 2*(1+2*stiffW 1 1)*‖symMap v‖ := by
    rw [← mul_pow] at b
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp b
  calc ‖phiMap (n:=n) (M:=M) hε hs (symMap v)‖ ≤ 2*(1+2*stiffW 1 1)*‖symMap v‖ := b'
    _ ≤ 2*(1+2*stiffW 1 1)*‖v‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖symMap v‖ ≤ ‖(symMap : QSpace n M →L[ℝ] QSpace n M)‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right symMap_norm (norm_nonneg _)
        _ = ‖v‖ := one_mul _

end phi

end
end SlabHeat3D.EulerSum
