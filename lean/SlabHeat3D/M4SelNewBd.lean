import SlabHeat3D.M4SelNew
import SlabHeat3D.M4OffMul
import SlabHeat3D.M4GrP

/-!
# M4: the two-new-leg term of the selected drift, bounded by the three-leg test

growing.tex, proof of le:gr-identities (two new legs): with the inserted position columns
`a_l` propagated by `F` (and one of them moved by the drift `W`), read by the pair
`𝖣=∑_i(a_ia_i^T)⊗(a_ia_i^T)`, the coefficients `m_{il}=(a_i·WFa_l)(a_i·Fa_l)` and the expansion
`Fa_l=∑_qG_{lq}c_q` of the third propagated column in the reading rows are local; the offsets
are enumerated and gr-weak's three-leg test `d(h)` pays for each (`two_new_read`):
`|⟨h,𝖣E_Jz⟩|≤‖P_0‖_off‖P_1‖_off‖G‖_off‖ζ‖d(h)`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The offset norm of an entrywise product.** -/
theorem offNorm_hadamard (P Q : Matrix J J ℝ) :
    offNorm (Matrix.of fun b c => P b c*Q b c) ≤ offNorm P*offNorm Q := by
  have hP : ∀ b c,|P b c| ≤ offNorm P := fun b c =>
    (single_le_sum (f:=fun c => |P b c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans (offNorm_row P b)
  have hpt : ∀ σ σ' x z,offEntry (Matrix.of fun b c => P b c*Q b c) σ σ' x z ≤ offNorm P*offEntry Q σ σ' x z := by
    intro σ σ' x z
    unfold offEntry
    split_ifs with h
    · simp only [Matrix.of_apply,abs_mul]
      exact mul_le_mul_of_nonneg_right (hP _ _) (abs_nonneg _)
    · rw [mul_zero]
  unfold offNorm
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun σ' _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => sup'_le _ _ fun x _ => (hpt σ σ' x z).trans ?_
  exact mul_le_mul_of_nonneg_left (le_sup' (fun x : I => offEntry Q σ σ' x z) (mem_univ x)) (offNorm_nonneg P)

/-- The chart as a matrix. -/
def chartM (B : Matrix I I ℝ) : Matrix J J ℝ := Matrix.of (chartEntry B)

theorem chart_mul (A B : Matrix I I ℝ) : chartM A*chartM B=chartM (A*B) := by
  ext b c
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  cases b <;> cases c <;> simp [chartM,chartEntry,Matrix.mul_apply]

omit [NeZero M] in
theorem chart_one : chartM (1 : Matrix I I ℝ)=1 := by
  ext b c
  cases b <;> cases c <;>
    simp only [chartM,Matrix.of_apply,chartEntry,Matrix.one_apply,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false]

/-- **Two new legs, bounded by the three-leg test.** -/
theorem two_new_read (B : Matrix I I ℝ) (hB : B*B⁻¹=1) (F W : Matrix J J ℝ) {j : ℕ} (sJ : Fin 3 → Fin j)
    (hsJ : Injective sJ) (d : J) (z : I → Ten J j) (h : Ten J j) :
    |⟪h, pairD (fun i => chartEntry B⁻¹ (.inl i)) (sJ 0) (sJ 1)
        (insJ sJ d ![fun l => W *ᵥ (F *ᵥ chartEntry B⁻¹ (.inl l)),fun l => F *ᵥ chartEntry B⁻¹ (.inl l),
          fun l => F *ᵥ chartEntry B⁻¹ (.inl l)] z)⟫_ℝ| ≤
      offNorm (chartM B⁻¹*(W*F)ᵀ*(chartM B⁻¹)ᵀ)*
        offNorm (chartM B⁻¹*Fᵀ*(chartM B⁻¹)ᵀ)*
        offNorm (chartM B⁻¹*Fᵀ*chartM B)*
        Real.sqrt (∑ l,∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*dRead B h := by
  set Ch : Matrix J J ℝ := chartM B⁻¹
  set P0 : Matrix J J ℝ := Ch*(W*F)ᵀ*Chᵀ
  set P1 : Matrix J J ℝ := Ch*Fᵀ*Chᵀ
  set G : Matrix J J ℝ := Ch*Fᵀ*chartM B
  set Wm : Matrix J J ℝ := Matrix.of fun b c => P0 b c*P1 b c
  have hdot0 : ∀ i l : I,Ch (.inl i) ⬝ᵥ (W *ᵥ (F *ᵥ Ch (.inl l)))=P0 (.inl l) (.inl i) := by
    intro i l
    simp only [P0,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,mul_sum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hdot1 : ∀ i l : I,Ch (.inl i) ⬝ᵥ (F *ᵥ Ch (.inl l))=P1 (.inl l) (.inl i) := by
    intro i l
    simp only [P1,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,mul_sum,sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hinv : chartM B*Ch=1 := by simp only [Ch]; rw [chart_mul,hB,chart_one]
  have hexp : ∀ l : I,F *ᵥ Ch (.inl l)=∑ q,G (.inl l) q • Ch q := by
    intro l
    funext y
    have e : (G*Ch) (.inl l) y=(Ch*Fᵀ) (.inl l) y := by
      simp only [G]; rw [Matrix.mul_assoc,hinv,Matrix.mul_one]
    rw [Matrix.mul_apply] at e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [pair_new_read sJ hsJ]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have e2 : ∀ l i : I,(Ch (.inl i) ⬝ᵥ (W *ᵥ (F *ᵥ Ch (.inl l)))*(Ch (.inl i) ⬝ᵥ (F *ᵥ Ch (.inl l))))*
      ∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
        read3 sJ hsJ (fun k (_ : Unit) => ![Ch (.inl i),Ch (.inl i),F *ᵥ Ch (.inl l)] k) h ((),ρ)=
      ∑ q,Wm (.inl l) (.inl i)*G (.inl l) q*∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
        read3 sJ hsJ (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) h ((),ρ) := by
    intro l i
    rw [hdot0,hdot1,hexp l]
    simp only [read3_col2_sum sJ hsJ,mul_sum,Wm,Matrix.of_apply]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun ρ _ => by
      rw [show (fun k (_ : Unit) => ![Ch (.inl i),Ch (.inl i),Ch q] k)=
        (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) from rfl]
      ring
  have e2' : ∀ l i : I,(chartEntry B⁻¹ (.inl i) ⬝ᵥ (W *ᵥ (F *ᵥ chartEntry B⁻¹ (.inl l)))*
      (chartEntry B⁻¹ (.inl i) ⬝ᵥ (F *ᵥ chartEntry B⁻¹ (.inl l))))*
      ∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
        read3 sJ hsJ (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),
          F *ᵥ chartEntry B⁻¹ (.inl l)] k) h ((),ρ)=
      ∑ q,Wm (.inl l) (.inl i)*G (.inl l) q*∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
        read3 sJ hsJ (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) h ((),ρ) :=
    e2
  simp_rw [e2']
  refine (off_pair_all B sJ hsJ h Wm G _).trans ?_
  have hw := offNorm_hadamard P0 P1
  have hs : 0 ≤ Real.sqrt (∑ l,∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*dRead B h :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => by split_ifs <;> positivity)
  have hG := offNorm_nonneg G
  calc offNorm Wm*offNorm G*Real.sqrt (∑ l,∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*
        dRead B h=offNorm Wm*offNorm G*(Real.sqrt (∑ l,∑ ρ : Rest sJ → J,
          (z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*dRead B h) := by ring
    _ ≤ offNorm P0*offNorm P1*offNorm G*(Real.sqrt (∑ l,∑ ρ : Rest sJ → J,
          (z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*dRead B h) := by gcongr
    _ = _ := by ring

end
end SlabHeat3D
