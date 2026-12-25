import SlabHeat3D.M4SelNewBd
import SlabHeat3D.M4TwoNewSlab

/-!
# M4: the two-new-leg term on the slab

growing.tex, proof of le:gr-identities: "In this short interval the read one-leg matrices may be
restricted to distance `n^{2/10000}` … When a same-degree first-order term reads and returns two
position legs, at least one remaining new leg sits at a fixed offset from the same base point, and
Lemma gr-weak pays `n^{-1/2}` times a coarse factor." With `B=U`, the propagation
`F=e^{τC^T}` and the drift `W=C^T` on the read new leg, the three offset norms of `two_new_read`
are at most a constant times `Φ(τ)³`, `Φ(τ)=4[e(2(2τκ/μ+2))³+(2(1+2/μ))³]` (le:gr-cost), with
constants depending on `ν` only (`slab_two_new`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

omit [NeZero M] in
theorem chartM_transpose (A : Matrix I I ℝ) : (chartM A : Matrix J J ℝ)ᵀ=chartM Aᵀ := by
  ext b c
  cases b <;> cases c <;> simp [chartM,chartEntry,Matrix.transpose_apply,eq_comm]

omit [NeZero M] in
theorem coordDist_comm (a b : J) : coordDist a b=coordDist b a := by
  unfold coordDist slabDistance; rw [slab_steps_symm]

/-- **The drift is local.** -/
theorem drift_off (U : Matrix I I ℝ) {L t : ℝ} (ht : 0<t)
    (h : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j)) :
    offNorm (energyDriftMatrix U) ≤ 4*(max L 2*(2*(1+1/t))^3) := by
  refine offNorm_decay _ (le_max_of_le_right zero_le_two) ht fun b c => ?_
  have hm : L ≤ max L 2 := le_max_left _ _
  have hp : 0 ≤ max L 2 := le_max_of_le_right zero_le_two
  cases b with
  | inl i =>
      cases c with
      | inl j => simp only [energyDriftMatrix,fromBlocks_apply₁₁,zero_apply,abs_zero]; positivity
      | inr j =>
          simp only [energyDriftMatrix,fromBlocks_apply₁₂,coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
          exact (h i j).trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
  | inr i =>
      cases c with
      | inl j =>
          simp only [energyDriftMatrix,fromBlocks_apply₂₁,neg_apply,abs_neg,coordDist,coordSite,Sum.elim_inl,
            Sum.elim_inr,id]
          exact (h i j).trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
      | inr j =>
          simp only [energyDriftMatrix,fromBlocks_apply₂₂,neg_apply,abs_neg,diagonal_apply]
          split_ifs with hij
          · subst hij
            rw [coordDist_self,mul_zero,Real.exp_zero,mul_one,abs_of_nonneg (friction_le_two i).1]
            exact (friction_le_two i).2.trans (le_max_right _ _)
          · rw [abs_zero]; positivity

end

variable {ν : ℝ}

set_option maxHeartbeats 2000000 in
/-- **Two new legs on the slab**: the read pair of position rows, the propagated new columns and
the drift on one of them give `K·Φ(τ)³·‖ζ‖·d(h)`. -/
theorem slab_two_new (hν : 0<ν) :
    ∃ K κ μ : ℝ,0 ≤ K ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {τ : ℝ},0 ≤ τ → ∀ {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (d : SlabCoord (Site n M))
      (z : Site n M → Ten (SlabCoord (Site n M)) j) (h : Ten (SlabCoord (Site n M)) j),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i) (sJ 0) (sJ 1)
          (insJ sJ d ![fun l => (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ
            newCol hν hε hs τ l,fun l => newCol hν hε hs τ l,fun l => newCol hν hε hs τ l] z)⟫_ℝ| ≤
        K*(4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3))^3*
          Real.sqrt (∑ l,∑ ρ : Rest sJ → SlabCoord (Site n M),(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*
          dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  obtain ⟨κ,μ,hκ,hμ,hflow⟩ := flow_locality hν
  set Cc := 4*(max L 1*(2*(1+1/t))^3)
  set Cd := 4*(max L 2*(2*(1+1/t))^3)
  have hCc : 0 ≤ Cc := by positivity
  have hCd : 0 ≤ Cd := by positivity
  refine ⟨Cc^6*Cd,κ,μ,by positivity,hκ,hμ,fun n M _ ε hε hs τ hτ j sJ hsJ d z h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set Φ := 4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3)
  have hu : Uᵀ=U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_energy_root_posDef (n:=n) (M:=M) hν zero_le_one hε hs).isHermitian.eq
  have hUinv : U*U⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  have dU : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).1
  have dUi : ∀ i j,|U⁻¹ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).2
  have dUiT : ∀ i j,|(U⁻¹)ᵀ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => by
    rw [transpose_apply,show slabDistance i j=slabDistance j i by unfold slabDistance; rw [slab_steps_symm]]
    exact dUi j i
  have oCh : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ) ≤ Cc := chart_off U⁻¹ ht dUi
  have oChT : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ)ᵀ ≤ Cc := by
    rw [chartM_transpose]; exact chart_off (U⁻¹)ᵀ ht dUiT
  have oChB : offNorm (chartM U : Matrix (SlabCoord (Site n M)) _ ℝ) ≤ Cc := chart_off U ht dU
  have oD : offNorm D ≤ Cd := drift_off U ht dU
  have eF : flowMat Dᵀ τ=oneLegMat U τ := by ext b c; rfl
  have oFT : offNorm (flowMat Dᵀ τ)ᵀ ≤ Φ := by
    rw [eF]
    refine offNorm_local _ (by positivity) hμ (fun b c => ?_) (fun b c => ?_)
    · rw [transpose_apply]; exact oneLegMat_le_one hu hτ c b
    · rw [transpose_apply,coordDist_comm]; exact hflow n M hε hs hτ c b
  have hΦ : 0 ≤ Φ := (offNorm_nonneg _).trans oFT
  have ea : (fun i => energyPositionRow U⁻¹ i)=fun i => chartEntry U⁻¹ (.inl i) :=
    funext fun i => funext fun c => (chart_row _ i c).symm
  have en : ∀ l,newCol hν hε hs τ l=flowMat Dᵀ τ *ᵥ chartEntry U⁻¹ (.inl l) := fun l => by
    rw [newCol]; exact congrArg _ (congrFun ea l)
  simp only [en]
  rw [ea]
  refine (two_new_read U hUinv (flowMat Dᵀ τ) Dᵀ sJ hsJ d z h).trans ?_
  have hsq : 0 ≤ Real.sqrt (∑ l,∑ ρ : Rest sJ → SlabCoord (Site n M),
      (z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))^2)*dRead U h :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => by split_ifs <;> positivity)
  set Ch : Matrix (SlabCoord (Site n M)) _ ℝ := chartM U⁻¹
  set F := flowMat Dᵀ τ
  have p0 : offNorm (Ch*(Dᵀ*F)ᵀ*Chᵀ) ≤ Cc*(Φ*Cd)*Cc := by
    rw [transpose_mul,transpose_transpose]
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChT (offNorm_nonneg _) (by positivity))
    refine (offNorm_mul _ _).trans (mul_le_mul oCh ?_ (offNorm_nonneg _) hCc)
    exact (offNorm_mul _ _).trans (mul_le_mul oFT oD (offNorm_nonneg _) hΦ)
  have p1 : offNorm (Ch*Fᵀ*Chᵀ) ≤ Cc*Φ*Cc := by
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChT (offNorm_nonneg _) (by positivity))
    exact (offNorm_mul _ _).trans (mul_le_mul oCh oFT (offNorm_nonneg _) hCc)
  have p2 : offNorm (Ch*Fᵀ*chartM U) ≤ Cc*Φ*Cc := by
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChB (offNorm_nonneg _) (by positivity))
    exact (offNorm_mul _ _).trans (mul_le_mul oCh oFT (offNorm_nonneg _) hCc)
  have a0 := offNorm_nonneg (Ch*(Dᵀ*F)ᵀ*Chᵀ)
  have a1 := offNorm_nonneg (Ch*Fᵀ*Chᵀ)
  have a2 := offNorm_nonneg (Ch*Fᵀ*chartM U)
  have hprod : offNorm (Ch*(Dᵀ*F)ᵀ*Chᵀ)*offNorm (Ch*Fᵀ*Chᵀ)*offNorm (Ch*Fᵀ*chartM U) ≤ Cc^6*Cd*Φ^3 := by
    have := mul_le_mul (mul_le_mul p0 p1 a1 (by positivity)) p2 a2 (by positivity)
    exact this.trans_eq (by ring)
  have hfin := mul_le_mul_of_nonneg_right hprod hsq
  refine le_of_eq_of_le (by ring) (hfin.trans_eq (by ring))

end
end SlabHeat3D
