import SlabHeat3D.M4WeightLoc
import SlabHeat3D.M4RetOldS

/-!
# M4, le:dir-return: the physical columns of a local weight

For a weight `S` with exponential row and column sums (`CLoc`), its physical coefficients on the rows
`S^Ta_i` (the hypothesis `hSloc` of `ret_S_loc`, `src_work_S`, `desc_rec_all_S`) decay exponentially:
`physCoef_U(S^Ta_i)_{q,l}=(ΨSΦ)_{i,(q,l)}` with `Ψ=\mathrm{diag}(U^{-1},0)`, `Φ=\mathrm{diag}(U^T,1)`
(`physCoef_eq`), and the three factors are `CLoc` (`root_cloc`, from `roots_decay215`), so
`|physCoef|\le κ_Ψκ_Sκ_Φe^{-μ\,dist(i,l)}` (`phys_loc`). `root_cloc` also gives the drift matrix.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- `physCoef_U(S^Ta_i)_{q,l}=(ΨSΦ)_{i,(q,l)}`. -/
theorem physCoef_eq (U : Matrix I I ℝ) (Sw : Matrix J J ℝ) (i : I) (q : Bool) (l : I) :
    physCoef U (Swᵀ *ᵥ energyPositionRow U⁻¹ i) q l=
      (fromBlocks U⁻¹ 0 0 0*Sw*fromBlocks Uᵀ 0 0 1 : Matrix J J ℝ) (Sum.inl i) (if q then Sum.inr l else Sum.inl l) := by
  cases q with
  | true =>
    simp only [physCoef,if_true,mulVec,dotProduct,transpose_apply,mul_apply,Fintype.sum_sum_type,energyPositionRow,
      Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      zero_apply,zero_mul,mul_zero,sum_const_zero,add_zero,zero_add,one_apply,mul_ite,mul_one,sum_ite_eq',mem_univ,
      if_true]
    exact sum_congr rfl fun u _ => mul_comm _ _
  | false =>
    simp only [physCoef,Bool.false_eq_true,if_false,mulVec,dotProduct,transpose_apply,mul_apply,Fintype.sum_sum_type,
      energyPositionRow,Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,zero_apply,zero_mul,mul_zero,sum_const_zero,add_zero,zero_add]
    simp only [mul_sum,sum_mul]
    first
    | exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    | (conv_lhs => rw [sum_comm]); exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    | (conv_rhs => rw [sum_comm]); exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- **The physical coefficients of a local weight.** -/
theorem phys_loc (U : Matrix I I ℝ) {Sw : Matrix J J ℝ} {μ κ1 κ κ2 : ℝ} (hμ : 0 ≤ μ)
    (hΨ : CLoc (fromBlocks U⁻¹ 0 0 0) μ κ1) (hS : CLoc Sw μ κ) (hΦ : CLoc (fromBlocks Uᵀ 0 0 1) μ κ2)
    (h1 : 0 ≤ κ1) (h0 : 0 ≤ κ) (h2 : 0 ≤ κ2) (i : I) (q : Bool) (l : I) :
    |physCoef U (Swᵀ *ᵥ energyPositionRow U⁻¹ i) q l| ≤ κ1*κ*κ2*Real.exp (-(μ*slabDistance i l)) := by
  rw [physCoef_eq]
  have h := rloc_entry (cloc_mul hμ (cloc_mul hμ hΨ hS h1 h0) hΦ (mul_nonneg h1 h0) h2) (Sum.inl i)
    (if q then Sum.inr l else Sum.inl l)
  refine h.trans (le_of_eq ?_)
  cases q <;> simp [coordDist,coordSite]

/-- **The energy roots and the drift have exponential row and column sums**, uniformly in the slab. -/
theorem root_cloc {ν : ℝ} (hν : 0<ν) :
    ∃ μ>0,∃ κ ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 0 0 0) μ κ ∧
      CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ 0 0 1) μ κ ∧
      CLoc (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)) μ κ ∧
      CLoc (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ μ κ := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set Q := max L 2
  have hQ : 0 ≤ Q := le_max_of_le_right (by norm_num)
  refine ⟨t/2,by positivity,Q*(2*(2*(1+1/(t-t/2)))^3),mul_nonneg hQ (by have : 0<t-t/2 := (by linarith); positivity),?_⟩
  intro n M _ ε hε hs
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hμ : t/2<t := by linarith
  have hd : ∀ i k : Site n M,0 ≤ slabDistance i k := fun i k => by unfold slabDistance; exact Nat.cast_nonneg _
  have hz : ∀ i k : Site n M,|(0 : Matrix (Site n M) (Site n M) ℝ) i k| ≤ Q*Real.exp (-(t*slabDistance i k)) :=
    fun i k => by simp only [zero_apply,abs_zero]; exact mul_nonneg hQ (Real.exp_pos _).le
  have hU : ∀ i k,|U i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    have := (hdec n M hε hs i k).1; rw [neg_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hUi : ∀ i k,|U⁻¹ i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    have := (hdec n M hε hs i k).2; rw [neg_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hsym : ∀ i k : Site n M,slabDistance i k=slabDistance k i := fun i k => by
    unfold slabDistance; rw [slab_steps_symm]
  have hUt : ∀ i k,|Uᵀ i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    rw [transpose_apply,hsym]; exact hU k i
  have hdiag : ∀ (f : Site n M → ℝ),(∀ i,|f i| ≤ 2) → ∀ i k,|diagonal f i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := by
    intro f hf i k
    by_cases h : i=k
    · subst h
      rw [diagonal_apply_eq,slab_distance_self,mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact (hf i).trans (le_max_right _ _)
    · rw [diagonal_apply_ne _ h,abs_zero]; exact mul_nonneg hQ (Real.exp_pos _).le
  have h1 : ∀ i k,|(1 : Matrix (Site n M) (Site n M) ℝ) i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := by
    intro i k
    have := hdiag (fun _ => 1) (fun _ => by norm_num) i k
    rwa [diagonal_one] at this
  have hfr : ∀ i,|(friction (n:=n) (M:=M)) i| ≤ 2 := fun i => by
    rw [abs_of_nonneg (friction_le_two i).1]; exact (friction_le_two i).2
  have hnU : ∀ i k,|(-U) i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by rw [neg_apply,abs_neg]; exact hU i k
  have hnUt : ∀ i k,|(-Uᵀ) i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    rw [neg_apply,abs_neg]; exact hUt i k
  have hnd : ∀ i k,|(-diagonal (friction (n:=n) (M:=M))) i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    rw [neg_apply,abs_neg]; exact hdiag _ hfr i k
  have hndt : ∀ i k,|(-diagonal (friction (n:=n) (M:=M)))ᵀ i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := fun i k => by
    rw [transpose_neg,diagonal_transpose]; exact hnd i k
  have hzt : ∀ i k : Site n M,|(0 : Matrix (Site n M) (Site n M) ℝ)ᵀ i k| ≤ Q*Real.exp (-(t*slabDistance i k)) := by
    rw [transpose_zero]; exact hz
  refine ⟨cloc_fromBlocks hQ hμ hUi hz hz hz,cloc_fromBlocks hQ hμ hUt hz hz h1,
    cloc_fromBlocks hQ hμ hz hU hnU hnd,?_⟩
  rw [energyDriftMatrix,fromBlocks_transpose,transpose_neg]
  exact cloc_fromBlocks hQ hμ hzt hnUt hUt hndt

end
end SlabHeat3D
