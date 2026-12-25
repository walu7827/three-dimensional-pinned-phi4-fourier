import SlabHeat3D.M4SrcSlabS

/-!
# M4, le:gr-read: the readings of the propagated rows are local

The hypothesis `hloc` of `desc_rec_all_S` and `src_work_S`:
`|a_l\cdot e^{tD}r_{q,i}|\le C_le^{tκ}e^{-μ\,dist(l,i)}`, where `a_l` is the position row of `U^{-1}` and
`r_{q,i}` the site reading row. The value is the entry `(ΨE_tΦ'^T)_{l,(q,i)}` with `E_t=e^{tD}`
(`flow_read_eq`); `E_t` is local with constant `e^{tκ}` (`exp_entry_le`), and `Ψ`, `Φ'=diag(U^{-1},1)` are
local (`roots_loc`), uniformly in the slab (`flow_hloc`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The matrix of `e^{tA}`. -/
def flowE (A : Matrix J J ℝ) (t : ℝ) : Matrix J J ℝ := fun a c => mflow A t (Pi.single c 1) a

theorem mflow_eq_mulVec (A : Matrix J J ℝ) (t : ℝ) (w : J → ℝ) : mflow A t w=flowE A t *ᵥ w := by
  have hw : w=∑ c,w c • (Pi.single c (1:ℝ) : J → ℝ) := by
    ext a; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  ext a
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,flowE]
  exact sum_congr rfl fun c _ => mul_comm _ _

theorem chart_fromBlocks (B : Matrix I I ℝ) (a b : J) : chartEntry B a b=fromBlocks B 0 0 1 a b := by
  cases a <;> cases b <;> simp [chartEntry,one_apply]

theorem flow_read_eq (A : Matrix I I ℝ) (Dm : Matrix J J ℝ) (t : ℝ) (q : Bool) (l i : I) :
    energyPositionRow A l ⬝ᵥ mflow Dm t (siteReadingRow A q i)=
      (fromBlocks A 0 0 0*flowE Dm t*(fromBlocks A 0 0 1)ᵀ : Matrix J J ℝ) (Sum.inl l) (if q then Sum.inr i else Sum.inl i) := by
  rw [mflow_eq_mulVec]
  cases q <;>
  · simp only [dotProduct,mulVec,mul_apply,transpose_apply,siteReadingRow,chart_fromBlocks,Fintype.sum_sum_type,
      energyPositionRow,Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,zero_mul,zero_apply,sum_const_zero,add_zero,Bool.false_eq_true,if_false,if_true,sum_mul,mul_sum]
    simp only [mul_zero,sum_const_zero,add_zero,zero_add,mul_add,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **The flow is local.** -/
theorem flowE_cloc {A : Matrix J J ℝ} {μ κ : ℝ} (hμ : 0<μ) (hκ : 0 ≤ κ) (hA : CLoc A μ κ) {t : ℝ} (ht : 0 ≤ t) :
    CLoc (flowE A t) (μ/2) (Real.exp (t*κ)*(2*(2*(1+1/(μ-μ/2)))^3)) := by
  refine cloc_of_entry (Real.exp_pos _).le (by linarith) fun a c => ?_
  exact exp_entry_le coordDist coordDist_self coordDist_tri hμ.le A hκ hA.1 ht a c

/-- **The readings of the propagated rows are local** (`hloc`), uniformly in the slab. -/
theorem flow_hloc {ν : ℝ} (hν : 0<ν) :
    ∃ μ>0,∃ κ ≥ 0,∃ Cl ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      ∀ t,0 ≤ t → ∀ (q : Bool) (l i : Site n M),
      |energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l ⬝ᵥ
        mflow (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)) t
          (siteReadingRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ q i)| ≤
        Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)) := by
  obtain ⟨μ,hμ,κ,hκ,h⟩ := roots_loc hν
  refine ⟨μ/2,by positivity,κ,hκ,κ*(2*(2*(1+1/(μ-μ/2)))^3)*(κ+1),?_,?_⟩
  · have : 0<μ-μ/2 := by linarith
    positivity
  intro n M _ ε hε hs t ht q l i
  obtain ⟨_,hΨ,_,hDt⟩ := h n M hε hs
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hD : CLoc (energyDriftMatrix U) μ κ := by
    have := cloc_transpose hDt; rwa [transpose_transpose] at this
  have hcd : ∀ a b : SlabCoord (Site n M),0 ≤ coordDist (n:=n) (M:=M) a b := fun a b => coordDist_nonneg a b
  have hΦ' : CLoc (fromBlocks U⁻¹ 0 0 1) μ (κ+1) := by
    have e : (fromBlocks U⁻¹ 0 0 1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)=
        fromBlocks U⁻¹ 0 0 0+diagonal (Sum.elim (fun _ => 0) (fun _ => 1)) := by
      rw [← fromBlocks_diagonal,diagonal_zero,fromBlocks_add]; simp [diagonal_one]
    rw [e]
    exact rloc_add hΨ (cloc_diagonal (fun a => by cases a <;> simp) μ)
  have hE := flowE_cloc hμ hκ hD ht
  have h2 : μ/2 ≤ μ := by linarith
  have hμ2 : 0<μ-μ/2 := by linarith
  have hm := cloc_mul (by positivity) (cloc_mul (by positivity) (rloc_rate hcd h2 hΨ) hE hκ (by positivity))
    (cloc_transpose (rloc_rate hcd h2 hΦ')) (by positivity) (by positivity)
  rw [flow_read_eq]
  refine (rloc_entry hm _ _).trans (le_of_eq ?_)
  have hd : coordDist (Sum.inl l : SlabCoord (Site n M)) (if q then Sum.inr i else Sum.inl i)=slabDistance l i := by
    cases q <;> simp [coordDist,coordSite]
  rw [hd]; ring

end
end SlabHeat3D
