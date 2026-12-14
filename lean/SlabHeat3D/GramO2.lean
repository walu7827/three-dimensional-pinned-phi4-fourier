import SlabHeat3D.EffectiveMatrix
import SlabHeat3D.OrthogonalDegreeBudget
import SlabHeat3D.GibbsDegreeParity

/-! # M3: the Gram matrix of `O₂` in the true Gibbs inner product

The proof of (stable) uses "`M_G=I+O(ε)` the true Gram matrix" of the
quadratic coefficients (paper, Lemma graded, `⟨O_jH,O_jK⟩_μ=j!⟨H,M_jK⟩`,
`M_j=I+O(ε)`). This file specializes the verified growing-degree Gram
expansion `orthogonal_degree_gram` to degree two and to the realization
`physicalO2` used in `K_e`:

`|⟨O₂C,O₂C'⟩_μ - 2⟨C,C'⟩| ≤ 2εr ‖C‖ ‖C'‖`, `r` a fixed constant.
-/

namespace SlabHeat3D
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

/-- A coefficient matrix as a two-slot complex tensor. -/
def quadTensor (C : Matrix J J ℝ) : (Fin 2 → J) → ℂ := fun a => (C (a 0) (a 1) : ℂ)

theorem sum_fin_two_slots (f : (Fin 2 → J) → ℂ) :
    (∑ a,f a)=∑ i,∑ j,f ![i,j] := by
  rw [← (piFinTwoEquiv (fun _ => J)).symm.sum_comp,Fintype.sum_prod_type]
  rfl

theorem energyTop_quad (B : Matrix (Site n M) (Site n M) ℝ) (C : Matrix J J ℝ) (x : Ph) :
    energyTop B (quadTensor C) x=(energyQuadratic B C x:ℂ) := by
  unfold energyTop energyQuadratic
  rw [sum_fin_two_slots]
  push_cast
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp [quadTensor,slotWeight,Fin.prod_univ_two]; ring

theorem quadTensor_sq (C : Matrix J J ℝ) : (∑ a,‖quadTensor C a‖^2)=quadraticCoeffSq C := by
  rw [← (piFinTwoEquiv (fun _ => J)).symm.sum_comp,Fintype.sum_prod_type,quadraticCoeffSq]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp [quadTensor,Complex.norm_real,sq_abs]

theorem quadTensor_symm {C : Matrix J J ℝ} (hC : Cᵀ=C) (p : Equiv.Perm (Fin 2)) (t : Fin 2 → J) :
    quadTensor C (slotPerm p t)=quadTensor C t := by
  simp only [quadTensor,slotPerm,Equiv.coe_fn_mk,Function.comp_apply]
  have hne : p 0 ≠ p 1 := p.injective.ne (by decide)
  have two : ∀ a b : Fin 2,a ≠ b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide
  rcases two _ _ hne with ⟨h0,h1⟩|⟨h0,h1⟩
  · rw [h0,h1]
  · rw [h0,h1]
    have := congrFun (congrFun hC (t 0)) (t 1)
    rw [Matrix.transpose_apply] at this; rw [this]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "γ" => gibbs n M ν g ε

/-- `O₂C` is the exact Gibbs grade of degree two with top tensor `C`. -/
theorem o2_isGibbsGrade (C : Matrix J J ℝ) :
    IsGibbsGrade U γ (quadTensor C) (fun x => (physicalO2 hν hg hε hs C x:ℂ)) := by
  have hgrade := physical_O2_exact_grade hν hg hε hs C
  constructor
  · -- the difference is the constant `-mean`
    have e : (fun x => (physicalO2 hν hg hε hs C x:ℂ))-energyTop U (quadTensor C)=
        fun _ => ((-∫ z,energyQuadratic U C z ∂γ : ℝ):ℂ) := by
      funext x
      simp only [Pi.sub_apply,energyTop_quad,physicalO2,centeredEnergyQuadratic]
      push_cast; ring
    rw [e]
    apply Submodule.subset_span
    exact ⟨0,by norm_num,_,ParityPolynomial.const _,rfl⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨d,hd,p,hp,rfl⟩
    have hpt := hp.temperate
    have hft := physicalO2_temperate hν hg hε hs C
    have hint : Integrable (fun x => p x*physicalO2 hν hg hε hs C x) γ :=
      (physical_temperate_integrable hν hg hε (hpt.mul hft)).1
    have zero : (∫ x,p x*physicalO2 hν hg hε hs C x ∂γ)=0 := by
      interval_cases d
      · have := hgrade.2 0 (by norm_num) p (by simpa using hp)
        simpa [mul_comm] using this
      · have := physical_gibbs_even_odd_orthogonal (j:=1) (k:=0) ν g ε hgrade.1 (by simpa using hp)
        simpa [mul_comm] using this
    have e : (fun x => conj ((p x:ℂ))*(physicalO2 hν hg hε hs C x:ℂ))=
        fun x => ((p x*physicalO2 hν hg hε hs C x : ℝ):ℂ) := by
      funext x; simp
    refine ⟨?_,?_⟩
    · change Integrable (fun x => conj ((p x:ℂ))*(physicalO2 hν hg hε hs C x:ℂ)) γ
      rw [e]; exact hint.ofReal
    · change (∫ x,conj ((p x:ℂ))*(physicalO2 hν hg hε hs C x:ℂ) ∂γ)=0
      rw [e,integral_complex_ofReal,zero]; simp

/-- **Gram comparison for `O₂`.** For small `ε` (uniformly in the size),
`|⟨O₂C,O₂C'⟩_μ - 2Σ CC'| ≤ 2εr‖C‖‖C'‖`. -/
theorem o2_gram {Cexp : ℝ} (hc : 2*gradeExponent ν g ≤ Cexp)
    (small : ε*Real.exp (Cexp*((2:ℕ)+1:ℝ)^4) ≤ 1/10) {C C' : Matrix J J ℝ} (hC : Cᵀ=C) (hC' : C'ᵀ=C') :
    |(∫ x,physicalO2 hν hg hε hs C x*physicalO2 hν hg hε hs C' x ∂γ)-2*∑ a,∑ b,C a b*C' a b| ≤
      2*(ε*Real.exp (Cexp*((2:ℕ)+1:ℝ)^4))*Real.sqrt (quadraticCoeffSq C)*Real.sqrt (quadraticCoeffSq C') := by
  obtain ⟨A,_,pair,bnd⟩ := orthogonal_degree_gram (n:=n) (M:=M) (L:=1) hν hg hε hs (b:=2) (by norm_num) hc small
  set r := Real.exp (Cexp*((2:ℕ)+1:ℝ)^4)
  obtain ⟨hint,hp⟩ := pair (quadTensor C) (quadTensor C') _ _ (o2_isGibbsGrade hν hg hε hs C)
    (o2_isGibbsGrade hν hg hε hs C')
  have hb := (bnd (quadTensor C') (quadTensor_symm hC')).1
  -- real form of the pairing
  have hreal : ((∫ x,physicalO2 hν hg hε hs C x*physicalO2 hν hg hε hs C' x ∂γ : ℝ):ℂ)=
      (2:ℂ)*∑ a,conj (quadTensor C a)*A (quadTensor C') a := by
    rw [← integral_complex_ofReal]
    have e : (fun x => ((physicalO2 hν hg hε hs C x*physicalO2 hν hg hε hs C' x : ℝ):ℂ))=
        fun x => conj ((physicalO2 hν hg hε hs C x:ℂ))*(physicalO2 hν hg hε hs C' x:ℂ) := by
      funext x; simp
    rw [e,hp]; norm_num [Nat.factorial]
  have hdiag : (∑ a,conj (quadTensor C a)*quadTensor C' a)=((∑ a,∑ b,C a b*C' a b : ℝ):ℂ) := by
    rw [sum_fin_two_slots]; push_cast
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp [quadTensor]
  -- the error term
  have herr : ‖∑ a,conj (quadTensor C a)*(A (quadTensor C') a-quadTensor C' a)‖ ≤
      Real.sqrt (quadraticCoeffSq C)*(ε*r*Real.sqrt (quadraticCoeffSq C')) := by
    calc ‖∑ a,conj (quadTensor C a)*(A (quadTensor C') a-quadTensor C' a)‖
        ≤ ∑ a,‖quadTensor C a‖*‖A (quadTensor C') a-quadTensor C' a‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro a _; rw [norm_mul,Complex.norm_conj]
      _ ≤ Real.sqrt (∑ a,‖quadTensor C a‖^2)*Real.sqrt (∑ a,‖A (quadTensor C') a-quadTensor C' a‖^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (quadraticCoeffSq C)*(ε*r*Real.sqrt (quadraticCoeffSq C')) := by
          rw [quadTensor_sq]
          gcongr
          rw [← quadTensor_sq C']
          calc Real.sqrt (∑ a,‖A (quadTensor C') a-quadTensor C' a‖^2)
              ≤ Real.sqrt ((ε*r)^2*∑ a,‖quadTensor C' a‖^2) := Real.sqrt_le_sqrt hb
            _ = ε*r*Real.sqrt (∑ a,‖quadTensor C' a‖^2) := by
                rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  -- combine
  set I := ∫ x,physicalO2 hν hg hε hs C x*physicalO2 hν hg hε hs C' x ∂γ
  set S := ∑ a,∑ b,C a b*C' a b
  have key : ((I-2*S : ℝ):ℂ)=(2:ℂ)*∑ a,conj (quadTensor C a)*(A (quadTensor C') a-quadTensor C' a) := by
    push_cast
    rw [hreal,← hdiag]
    simp only [mul_sub,Finset.sum_sub_distrib]
  have := congrArg norm key
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul] at this
  rw [this]
  norm_num
  nlinarith [herr,norm_nonneg (∑ a,conj (quadTensor C a)*(A (quadTensor C') a-quadTensor C' a))]

end
end SlabHeat3D
