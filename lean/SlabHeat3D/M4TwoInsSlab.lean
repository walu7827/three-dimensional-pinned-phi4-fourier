import SlabHeat3D.M4TwoIns
import SlabHeat3D.M4TwoNewSlab
import SlabHeat3D.M4GrPComm
import SlabHeat3D.M4GrShiftTele

/-!
# M4: the insertion `𝒫_j` under a two-leg reading on the slab

growing.tex, proof of le:gr-coarse: "each term is a product of one-leg factors commuting with
the propagation of that interval ... the offsets of any two-leg reading are summed at the end".

The columns of a two-leg reading are `e^{hC}b^{p}_{τ(i)}` (`rdCol`). A factor `U(H)` on a marked
leg adds `H` to its time; `S_zU(H+τ)` adds `H+τ` and translates its site map, since the
translations commute with the drift (`tShift_comm`) and the reading rows of `U^{-1}` are
covariant (`root_shift_inv`). The factors on the unread legs are contractions
(`termMat_contract`). Hence (`grP_read`)
`‖D_s(h,τ)𝒫_jW‖≤∑_i∑_ν|a_ν|‖D_s(h',τ')W‖`, the reading of `W` in the same class with
`h'_k=h_k+H(+τ_ν)` and translated site maps.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The translation of a site. -/
def sSh (z : ℤ × ℤ) (x : I) : I := (x.1,x.2+((z.1:ZMod M),(z.2:ZMod M)))

theorem sSh_inj (z : ℤ × ℤ) : Injective (sSh (n:=n) (M:=M) z) := by
  intro x y e
  simp only [sSh,Prod.mk.injEq,add_left_inj] at e
  exact Prod.ext e.1 e.2

theorem Uinv_shift (z : ℤ × ℤ) (x y : I) : (U)⁻¹ (sSh z x) (sSh z y)=(U)⁻¹ x y := by
  set e := transverseTranslate (n:=n) (M:=M) ((z.1:ZMod M),(z.2:ZMod M))
  have h : (U).submatrix e e=U := by
    ext a b; exact root_shift_inv hν hε hs _ a b
  have h2 : (U)⁻¹.submatrix e e=(U)⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv,h]
  exact congrArg (fun L => L x y) h2

theorem chart_shift (z : ℤ × ℤ) (x y : J) :
    chartEntry (U)⁻¹ (shiftCoord z x) (shiftCoord z y)=chartEntry (U)⁻¹ x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact Uinv_shift hν hε hs z x y
  · rfl
  · rfl
  · show (if sSh z x=sSh z y then (1:ℝ) else 0)=if x=y then 1 else 0
    simp only [(sSh_inj z).eq_iff]

theorem tShift_transpose_mulVec (z : ℤ × ℤ) (v : J → ℝ) (c : J) :
    ((tShift (n:=n) (M:=M) z)ᵀ *ᵥ v) c=v (shiftCoord (-z) c) := by
  simp only [mulVec,dotProduct,transpose_apply,tShift]
  have : ∀ b,(c=shiftCoord z b)=(b=shiftCoord (-z) c) := fun b => by
    apply propext; constructor
    · rintro rfl; exact ((shiftEquiv (n:=n) (M:=M) z).symm_apply_apply b).symm
    · rintro rfl; exact ((shiftEquiv (n:=n) (M:=M) z).apply_symm_apply c).symm
  simp only [this,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

/-- **The reading rows are covariant**: `S_z^Tb^p_j=b^p_{j+z}`. -/
theorem row_shift (z : ℤ × ℤ) (p : Bool) (x : I) :
    (tShift (n:=n) (M:=M) z)ᵀ *ᵥ siteReadingRow (U)⁻¹ p x=siteReadingRow (U)⁻¹ p (sSh z x) := by
  funext c
  rw [tShift_transpose_mulVec]
  have e : shiftCoord z (shiftCoord (-z) c)=c := (shiftEquiv (n:=n) (M:=M) z).apply_symm_apply c
  simp only [siteReadingRow]
  rw [← chart_shift hν hε hs z _ (shiftCoord (-z) c),e]
  cases p <;> rfl

/-- The translated site map. -/
def shMap (z : ℤ × ℤ) (τm : I → Option I) : I → Option I := fun i => (τm i).map (sSh z)

theorem shMap_inj (z : ℤ × ℤ) {τm : I → Option I} (h : OptInj τm) : OptInj (shMap z τm) := by
  intro i i' y h1 h2
  simp only [shMap,Option.map_eq_some_iff] at h1 h2
  obtain ⟨a,ha,rfl⟩ := h1
  obtain ⟨b,hb,e⟩ := h2
  exact h i i' a ha (by rw [hb,sSh_inj z e])

theorem offCol_shift (z : ℤ × ℤ) (p : Bool) (τm : I → Option I) (i : I) :
    (tShift (n:=n) (M:=M) z)ᵀ *ᵥ offCol U p τm i=offCol U p (shMap z τm) i := by
  simp only [offCol,shMap]
  cases τm i with
  | none => simp
  | some x => exact row_shift hν hε hs z p x

theorem mflow_comm {σ : Type*} [Fintype σ] [DecidableEq σ] (A S : Matrix σ σ ℝ) (h : Commute S A) (t : ℝ)
    (v : σ → ℝ) : mflow A t (S *ᵥ v)=S *ᵥ mflow A t v := by
  have hc : Commute S.mulVecLin.toContinuousLinearMap (t • A.mulVecLin.toContinuousLinearMap) := by
    refine Commute.smul_right ?_ t
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.mul_apply,LinearMap.coe_toContinuousLinearMap',mulVecLin_apply,
      mulVec_mulVec,h.eq]
  have := hc.exp_right
  exact (congrArg (fun L : (σ → ℝ) →L[ℝ] (σ → ℝ) => L v) this.eq).symm

theorem oneLeg_flowMat (U' : Matrix I I ℝ) (t : ℝ) : oneLegMat U' t=flowMat (energyDriftMatrix U')ᵀ t := by
  ext b c
  have := congrFun (oneLeg_mv U' t (Pi.single c 1)) b
  rw [mulVec_single_one] at this
  simp only [flowMat,Matrix.of_apply]
  rw [← this]
  rfl

/-- **One expanded term on a reading column.** -/
theorem termMat_col (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) (h : ℝ) (p : Bool) (τm : I → Option I) (x : I) :
    (termMat U H τ z i l)ᵀ *ᵥ mflow (D) h (offCol U p τm x)=
      if l=i then mflow (D) (H+τ+h) (offCol U p (shMap z τm) x) else mflow (D) (H+h) (offCol U p τm x) := by
  unfold termMat
  split_ifs
  · rw [transpose_mul,← mulVec_mulVec,oneLeg_flowMat,flowMat_transpose_mulVec]
    have hc : Commute (tShift (n:=n) (M:=M) z)ᵀ (D) := by
      have e := congrArg transpose (tShift_comm (n:=n) (M:=M) hν hε hs z).eq
      rw [transpose_mul,transpose_mul,transpose_transpose] at e
      exact e.symm
    rw [← mflow_comm (D) _ hc,offCol_shift hν hε hs,← mflow_add]
  · rw [oneLeg_flowMat,flowMat_transpose_mulVec,← mflow_add]

/-- The reading times after the term `i`, `ν`. -/
def insH {j : ℕ} (s2 : Fin 2 → Fin j) (H τ : ℝ) (i : Fin j) (h : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => if s2 k=i then H+τ+h k else H+h k

/-- The site maps after the term `i`, `ν`. -/
def insT {j : ℕ} (s2 : Fin 2 → Fin j) (z : ℤ × ℤ) (i : Fin j) (τm : Fin 2 → I → Option I) : Fin 2 → I → Option I :=
  fun k => if s2 k=i then shMap z (τm k) else τm k

theorem insT_inj {j : ℕ} (s2 : Fin 2 → Fin j) (z : ℤ × ℤ) (i : Fin j) {τm : Fin 2 → I → Option I}
    (h : ∀ k,OptInj (τm k)) : ∀ k,OptInj (insT s2 z i τm k) := fun k => by
  unfold insT; split_ifs
  · exact shMap_inj z (h k)
  · exact h k

/-- **The insertion under a two-leg reading.** -/
theorem grP_read {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) {ι : Type*} [Fintype ι] {H : ℝ} (hH : 0 ≤ H)
    (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (z : ι → ℤ × ℤ) (h : Fin 2 → ℝ) (p : Fin 2 → Bool)
    (τm : Fin 2 → I → Option I) (dd : J) (W : Ten J j) :
    ‖readML s2 hs2 (rdCol hν hε hs h p τm) (grP U H a τ z j W)‖ ≤
      ∑ i : Fin j,∑ ν',abs (a ν')*‖readML s2 hs2 (rdCol hν hε hs (insH s2 H (τ ν') i h) p (insT (n:=n) (M:=M) s2 (z ν') i τm)) W‖ := by
  have hu := root_symm (n:=n) (M:=M) hν zero_le_one hε hs
  simp only [grP,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun ν' _ => ?_))
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [show termOp U H (τ ν') (z ν') i W=WithLp.toLp 2 (genFlow (termMat U H (τ ν') (z ν') i) W.ofLp) from by
    rw [← termOp_genFlow]]
  refine (readML_genFlow s2 hs2 _ _ (fun l _ => termMat_contract hu hH (hτ ν') (z ν') i l) dd W).trans (le_of_eq ?_)
  congr 2
  congr 1
  funext k x
  simp only [rdCol,termMat_col hν hε hs,insH,insT]
  split_ifs <;> rfl

end

end SlabHeat3D
