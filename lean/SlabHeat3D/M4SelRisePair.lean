import SlabHeat3D.M4SelTwoOld
import SlabHeat3D.M4SelNewSlab

/-!
# M4: the window rise of the selected drift, the read pair and its drift leg

growing.tex, proof of le:gr-identities: the window rise is paired with the test through the
selected drift `∑_s𝖣_s∑_{q∈s}(C^T)_q`. For one insertion term `E_σ riseTen Y` of the rise,
propagated for the time `τ`, and one read pair with the drift on one of its legs, the three
cases of the pair (two new legs, one new and one old, two old) are put into the forms of
`slab_two_new`, `one_old_slab` and `two_old_rd`. This file has the tools:

* `pairD_swap`, `legOp_insJ0`: the order of the pair, the drift on the first inserted slot;
* `readML_legOp`, `readML_negcol`: the drift on a read leg changes its column, a sign of a
  column does not change the reading norm;
* `km_entry`, `drift_offT`: the coefficient of a read new leg is an entry of
  `Ch·Gᵀ·Chᵀ`, the transposed drift is local;
* `pair_h_read`: `‖D_s(a,a)h‖≤P‖h‖`;
* `rise_two_new`: the two-new case for the rise, `≤KΦ(τ)³‖Y‖d(h)`.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem pairD_swap {I : Type*} [Fintype I] (a : I → J → ℝ) (r l : Fin j) : pairD a r l=pairD a l r := by
  by_cases h : r=l
  · subst h; rfl
  · unfold pairD
    exact sum_congr rfl fun i _ => legOp_comm _ _ h

/-- **A one-leg operator on the first inserted slot moves onto its column.** -/
theorem legOp_insJ0 {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (M : Matrix J J ℝ)
    (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) :
    legOp M (sJ 0) (insJ sJ d e z)=insJ sJ d (update e 0 fun l => M *ᵥ e 0 l) z := by
  unfold insJ
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  have n02 : sJ 0 ≠ sJ 2 := hsJ.ne (by decide)
  have n01 : sJ 0 ≠ sJ 1 := hsJ.ne (by decide)
  have c2 := congrArg (fun T => T (legOp (colMat d (e 1 l)) (sJ 1) (legOp (colMat d (e 0 l)) (sJ 0) (z l))))
    (legOp_comm M (colMat d (e 2 l)) n02)
  have c1 := congrArg (fun T => T (legOp (colMat d (e 0 l)) (sJ 0) (z l))) (legOp_comm M (colMat d (e 1 l)) n01)
  simp only [ContinuousLinearMap.comp_apply] at c2 c1
  rw [c2,c1,legOp_colMat_comp]
  simp

variable {m : ℕ} (s : Fin m → Fin j) (hs : Injective s)

theorem readML_legOp {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (M : Matrix J J ℝ) (k : Fin m) (K : Ten J j) :
    readML s hs c (legOp M (s k) K)=readML s hs (setColM c k fun i => Mᵀ *ᵥ c k i) K := by
  refine PiLp.ext fun q => ?_
  rw [readML_apply,readML_apply,readM_legOp]

/-- **A sign on one column does not change the reading norm.** -/
theorem readML_negcol {ι : Type*} [Fintype ι] (c : Fin m → ι → J → ℝ) (k : Fin m) (K : Ten J j) :
    ‖readML s hs (setColM c k fun i => -c k i) K‖=‖readML s hs c K‖ := by
  have e : readML s hs (setColM c k fun i => -c k i) K=-readML s hs c K := by
    refine PiLp.ext fun q => ?_
    rw [readML_apply,PiLp.neg_apply,readML_apply]
    simp only [readM,← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hp : (∏ k',setColM c k (fun i => -c k i) k' q.1 (y k'))=-(∏ k',c k' q.1 (y k')) := by
      have : ∀ k',setColM c k (fun i => -c k i) k' q.1 (y k')=(if k'=k then -1 else 1)*c k' q.1 (y k') := by
        intro k'; by_cases hk : k'=k
        · subst hk; simp [setColM]
        · simp [setColM,hk]
      simp only [this,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
      ring
    rw [hp]; ring
  rw [e,norm_neg]

end SlabHeat3D.Tensor

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

omit [NeZero M] in
theorem outJ_perm {j : ℕ} (sJ : Fin 3 → Fin j) (π : Equiv.Perm (Fin 3)) : outJ (sJ ∘ π)=outJ sJ := by
  ext r; simp only [outJ,mem_filter,mem_univ,true_and,mem_range_perm]

/-- **The coefficient of a read new leg is an entry of `Ch·Gᵀ·Chᵀ`.** -/
theorem km_entry (B : Matrix I I ℝ) (G : Matrix J J ℝ) (i l : I) :
    energyPositionRow B l ⬝ᵥ (G *ᵥ chartEntry B (.inl i))=
      (chartM B*Gᵀ*(chartM B)ᵀ : Matrix J J ℝ) (.inl i) (.inl l) := by
  simp only [Matrix.mul_apply,transpose_apply,chartM,Matrix.of_apply,dotProduct,mulVec,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← chart_row]; ring

theorem drift_entry (U : Matrix I I ℝ) {L t : ℝ} (h : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j))
    (b c : J) : |energyDriftMatrix U b c| ≤ max L 2*Real.exp (-t*coordDist b c) := by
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

/-- **The transposed drift is local.** -/
theorem drift_offT (U : Matrix I I ℝ) {L t : ℝ} (ht : 0<t)
    (h : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j)) :
    offNorm (energyDriftMatrix U)ᵀ ≤ 4*(max L 2*(2*(1+1/t))^3) := by
  refine offNorm_decay _ (le_max_of_le_right zero_le_two) ht fun b c => ?_
  rw [transpose_apply,coordDist_comm]
  exact drift_entry U h c b

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The pair reading of the test**: `‖D_s(a,a)h‖≤P‖h‖`. -/
theorem pair_h_read {j : ℕ} (s : Fin 2 → Fin j) (hs2 : Injective s) (h : Ten J j) :
    ‖readML s hs2 (fun _ => fun i => energyPositionRow U⁻¹ i) h‖ ≤ physRowConst ν*‖h‖ := by
  have hP := physRowConst_nonneg ν
  have hb := readM_bessel s hs2 (fun (_ : Fin 2) i => energyPositionRow U⁻¹ i) 0 hP
    (fun v => by simpa [dotProduct_comm] using epr_bessel hν hε hs v) (fun k _ i => epr_length hν hε hs i) h
  rw [← norm_readML_sq] at hb
  have : ‖readML s hs2 (fun _ => fun i => energyPositionRow U⁻¹ i) h‖^2 ≤ (physRowConst ν*‖h‖)^2 := by
    refine hb.trans (le_of_eq ?_); norm_num; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

end

variable {ν : ℝ}

/-- **Two new legs read, for the rise**: the pair `σk₁,σk₂` with the drift on `σk₁`,
`|⟨h,𝖣(C^T)_{σk₁}e^{τ𝖢}E_σriseTen Y⟩|≤KΦ(τ)³‖Y‖d(h)`. -/
theorem rise_two_new (hν : 0<ν) :
    ∃ K κ μ : ℝ,0 ≤ K ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 k2 : Fin 3),k1 ≠ k2 →
      ∀ (dd : SlabCoord (Site n M)) (Y : SlotArray (SlabCoord (Site n M)) (d+1))
        (h : Ten (SlabCoord (Site n M)) (d+3)),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i)
          (riseSlots σ k1) (riseSlots σ k2)
          (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ (riseSlots σ k1)
            (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
              (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l)
                (riseTen Y σ dd))))⟫_ℝ| ≤
        K*(4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3))^3*
          ‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*
          dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h := by
  obtain ⟨K,κ,μ,hK,hκ,hμ,hb⟩ := slab_two_new hν
  refine ⟨K,κ,μ,hK,hκ,hμ,fun n M _ ε hε hs hn τ hτ d σ k1 k2 hk dd Y h => ?_⟩
  obtain ⟨k3,hk3⟩ := fin3_third' k1 k2 hk
  set π := perm3 k1 k2 k3 ⟨hk,hk3.1,hk3.2⟩
  set sJ := riseSlots σ ∘ π
  have hsJ : Injective sJ := perm_inj _ (riseSlots_inj σ) π
  have e0 : sJ 0=riseSlots σ k1 := by simp [sJ,π,perm3]
  have e1 : sJ 1=riseSlots σ k2 := by simp [sJ,π,perm3]
  rw [← e0,← e1,← insJ_perm (riseSlots σ) (riseSlots_inj σ) π,exp_insJ sJ hsJ,legOp_insJ0 sJ hsJ]
  set w := fun l => NormedSpace.exp (τ • ∑ r ∈ outJ sJ,
    legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ r) (riseTen Y σ dd l)
  have ecol : (update (fun (_ : Fin 3) l => flowMat (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ τ *ᵥ
      energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l) 0 fun l =>
        (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ
          (flowMat (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ τ *ᵥ
            energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l))=
      ![fun l => (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ newCol hν hε hs τ l,
        fun l => newCol hν hε hs τ l,fun l => newCol hν hε hs τ l] := by
    funext k l
    fin_cases k <;> rfl
  rw [ecol]
  refine (hb n M hε hs hτ sJ hsJ dd w h).trans ?_
  have hd : 0 ≤ dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h :=
    Real.iSup_nonneg fun _ => by split_ifs <;> positivity
  have hΦ : 0 ≤ K*(4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3))^3 := by positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hΦ) hd
  have hw : ∑ l,‖w l‖^2 ≤ ‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖^2 := by
    have := riseTen_exp_norm hν hε hs hn Y σ dd hτ
    simpa only [w,sJ,outJ_perm] using this
  refine (Real.sqrt_le_sqrt ((sum_le_sum fun l _ => ?_).trans hw)).trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)))
  rw [norm_sq_splitE sJ hsJ (w l)]
  refine sum_le_sum fun ρ _ => ?_
  exact single_le_sum (f:=fun y : Fin 3 → SlabCoord (Site n M) => (w l).ofLp ((splitE sJ hsJ).symm (y,ρ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)

end SlabHeat3D
