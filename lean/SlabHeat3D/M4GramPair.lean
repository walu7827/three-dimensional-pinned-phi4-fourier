import SlabHeat3D.M4SelSum

/-!
# M4: the Gram two-leg term of a grade

growing.tex, proof of le:gr-identities ("the separated inputs … are paid by the two-leg
readings"): the term `3ε·nε(j+2)!⟨𝖱h,E'∑𝖣Z_{i+1}⟩` of `grade_full` keeps the two-leg action
`∑𝖣=apR` on the next level. Each `⟨L,𝖣_sK⟩` is bounded by the readings of both sides
(`pairD_read_cs`, `pair_h_read`), the reading of `K` at zero time with position rows
(`epr_offCol`). So (`gram_read`) `|⟨L,∑𝖣K⟩|≤C(j,2)P‖L‖β`, and on a summed level
(`gram_sum_level`) `β=A·brk(nT)+P∫_{r-T}^r‖nε𝖱Z_i+b_0𝒫(Z_{i+1}-Z_{i+1,P})‖` by `read_cut`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs


/-- `grade_full`'s two-leg reading in the real form. -/
theorem gram_term_eq {d : ℕ} (B : Matrix I I ℝ) (hh : SlotArray J (d+3)) (Zh : Ten J (d+3)) (hZh : SlotSymmetric Zh.ofLp) :
    (∑ t,hh t*((allPairs B (symC _ hZh).val) t).re)=⟪(WithLp.toLp 2 hh : Ten J (d+3)), apR B Zh⟫_ℝ := by
  rw [← re_cTen]
  exact sum_congr rfl fun t _ => by rw [show (symC _ hZh).val=cTen Zh from rfl,allPairs_ten]

/-- **The two-leg action through the zero-time readings.** -/
theorem gram_read {j : ℕ} (K L : Ten J (j+1)) {β : ℝ}
    (hK : ∀ (s2 : Fin 2 → Fin (j+1)) (hs2 : Injective s2),
      ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ i => some i)) K‖ ≤ β) :
    |⟪L, apR (U)⁻¹ K⟫_ℝ| ≤ ((j+1).choose 2:ℕ)*(physRowConst ν*‖L‖*β) := by
  simp only [apR,ContinuousLinearMap.coe_sum',Finset.sum_apply,inner_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ s : LegPair (j+1),|⟪L, pairD (fun i => energyPositionRow (U)⁻¹ i) (legOfPair s 0)
      (legOfPair s 1) K⟫_ℝ| ≤ physRowConst ν*‖L‖*β := by
    intro s
    set s2 : Fin 2 → Fin (j+1) := ![legOfPair s 0,legOfPair s 1]
    have hs2 : Injective s2 := pair_inj s
    have hpair : |⟪L, pairD (fun i => energyPositionRow (U)⁻¹ i) (s2 0) (s2 1) K⟫_ℝ| ≤
        ‖readML s2 hs2 (fun _ i => energyPositionRow (U)⁻¹ i) L‖*
          ‖readML s2 hs2 (fun _ i => energyPositionRow (U)⁻¹ i) K‖ := by
      rw [real_inner_comm]
      have := pairD_read_cs s2 hs2 (Sum.inl (Classical.arbitrary I)) (fun i => energyPositionRow (U)⁻¹ i) K L
      rwa [mul_comm] at this
    refine hpair.trans ?_
    have hh := pair_h_read hν hε hs s2 hs2 L
    have eC : (fun (_ : Fin 2) (i : I) => energyPositionRow (U)⁻¹ i)=
        rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ i => some i) := by
      funext k i; simp only [rdCol,mflow_zero]; exact (epr_offCol hν hε hs i).symm
    have key := hK s2 hs2
    rw [← eC] at key
    have hβ : 0 ≤ β := (norm_nonneg _).trans key
    have hP := physRowConst_nonneg ν
    exact (mul_le_mul hh key (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  refine (sum_le_sum fun s _ => each s).trans (le_of_eq ?_)
  rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]

/-- **The Gram two-leg term on a summed level.** -/
theorem gram_sum_level (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P i : ℕ) (hsc : 0 ≤ sc (i+1))
    {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (htw : TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) (r-T)) Th A)
    (L : Ten J (2*i+3+3)) :
    |⟪L, apR (U)⁻¹ (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)⟫_ℝ| ≤
      ((2*i+3+2+1).choose 2:ℕ)*(physRowConst ν*‖L‖*(A*brk n (n*T)+physRowConst ν*
        ∫ u in (r-T)..r,‖((n:ℝ)*ε) • riseL (U)⁻¹ (2*i+3) (slabSum hν hε hs b0 H sc a τ z χ S0 P i u)+
          b0 • grP (U) H a τ z (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u-
            recSlab (U) (U)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)‖)) := by
  set Zs := slabSum hν hε hs b0 H sc a τ z χ S0 P
  have cZ : ∀ k,Continuous (Zs k) := fun k => continuous_finset_sum _ fun l _ =>
    rec_slab_cont (U) (U)⁻¹ ε b0 H sc a τ z S0 hχ k l
  have cf : Continuous fun u => ((n:ℝ)*ε) • riseL (U)⁻¹ (2*i+3) (Zs i u)+
      b0 • grP (U) H a τ z (2*(i+1)+4) (Zs (i+1) u-recSlab (U) (U)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u) :=
    (((riseL (U)⁻¹ (2*i+3)).continuous.comp (cZ i)).const_smul _).add
      (((grP (U) H a τ z (2*(i+1)+4)).continuous.comp ((cZ (i+1)).sub
        (rec_slab_cont (U) (U)⁻¹ ε b0 H sc a τ z S0 hχ (i+1) P))).const_smul b0)
  have eZ : ∀ r',Zs (i+1) r'=_ := fun r' => slabSum_duh hν hε hs b0 H sc a τ z hχ S0 P i r'
  refine gram_read hν hε hs _ L fun s2 hs2 => ?_
  rw [eZ] at htw ⊢
  exact read_cut hν hε hs hn hsc cf hT hTh htw s2 hs2 _ _ (fun _ => optInj_some (n:=n) (M:=M))

theorem twoRd_zero {j : ℕ} (T : ℝ) : TwoRd hν hε hs (0 : Ten J j) T 0 := fun s2 hs2 h0 hh hh0 hlo hhi p τm hτm => by
  simp

theorem twoRd_finsum {j : ℕ} {κ : Type*} (S : Finset κ) (W : κ → Ten J j) {T : ℝ} (A : κ → ℝ)
    (h : ∀ l ∈ S,TwoRd hν hε hs (W l) T (A l)) : TwoRd hν hε hs (∑ l ∈ S,W l) T (∑ l ∈ S,A l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using twoRd_zero hν hε hs (j:=j) T
  | insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact twoRd_add hν hε hs (h x (mem_insert_self x S)) (ih fun l hl => h l (mem_insert_of_mem hl))

/-- **The two-leg constant of a summed level** from those of its insertion counts
(`rec_twoRd`, read up to the shortest of their times). -/
theorem twoRd_slabSum (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) {T : ℝ} (Tl Al : ℕ → ℝ) (hT : ∀ l ≤ P,T ≤ Tl l)
    (h : ∀ l ≤ P,TwoRd hν hε hs (recSlab (U) (U)⁻¹ ε b0 H sc a τ z χ S0 i l r) (Tl l) (Al l)) :
    TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P i r) T (∑ l ∈ range (P+1),Al l) :=
  twoRd_finsum hν hε hs _ _ _ fun l hl => twoRd_mono hν hε hs (hT l (Nat.lt_succ_iff.1 (mem_range.1 hl))) le_rfl
    (h l (Nat.lt_succ_iff.1 (mem_range.1 hl)))

end
end SlabHeat3D
