import SlabHeat3D.M4RootLip
import SlabHeat3D.M4GrLayerStar

/-!
# M4: le:gr-layer, the bound on `‖C_j^0Z‖`

growing.tex, le:gr-layer, second bound, the `C_j^0` half, where `C_j^0` is "the
sum of the free-end bare harmonic generators without friction". Proof: "The
skew parts of the open and free-end one-leg generators differ by `Cε`, by the
shift of the self-consistent stiffness and the operator Lipschitz bound of the
square root on a positive spectral interval; with the friction this gives the
second bound."

Here the free-end bare root is `U_0=√K_0`, `K_0=ν²+Δ_free` (the open-slab
Hartree matrix at `ε=0`), and `C^0=((0,U_0),(-U_0,0))`. The stiffness shift is
`K_ε-K_0=diag(3εv)` with `0<v≤1/ν²`, so `root_lipschitz` gives
`|(U_ε-U_0)x|≤(3ε/(2ν³))|x|`; with `C^T=C^{0T}+D-Γ` this yields
`‖C_j^0Z‖≤‖C_jZ‖+j(3ε/(2ν³))‖Z‖+√j(‖Z‖‖C_jZ‖)^{1/2}` (`gr_layer_free`). Under the
coarse input the middle term is `j(3ε/(2ν³))F`; it is negligible in the regime
`b_0=nε²` fixed of the paper, which enters only at assembly.
-/

namespace SlabHeat3D
open Matrix Finset Function Tensor
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem zero_stiff {ν : ℝ} (hν : 0<ν) : 3*(0:ℝ)<ν^4 := by simpa using pow_pos hν 4

/-- The free-end bare root `U_0=√K_0`. -/
def freeRoot (n M : ℕ) [NeZero M] {ν : ℝ} (hν : 0<ν) : Matrix (Site n M) (Site n M) ℝ :=
  hartreeEnergyRoot n M hν zero_le_one le_rfl (zero_stiff hν)

/-- The free-end bare one-leg generator without friction, `C^0`. -/
def freeDrift (U₀ : Matrix I I ℝ) : Matrix J J ℝ := fromBlocks 0 U₀ (-U₀) 0

/-- The off-diagonal perturbation `D=((0,-X),(X,0))`. -/
def rootPert (X : Matrix I I ℝ) : Matrix J J ℝ := fromBlocks 0 (-X) X 0

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

theorem hroot_symm {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :
    (hartreeEnergyRoot n M hν hg hε hs)ᵀ=hartreeEnergyRoot n M hν hg hε hs := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef (n:=n) (M:=M) hν hg hε hs).isHermitian.eq

theorem hroot_lower {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (x : Field n M) :
    ν*(x ⬝ᵥ x) ≤ (hartreeEnergyRoot n M hν zero_le_one hε hs *ᵥ x) ⬝ᵥ x := by
  refine root_lower (hroot_symm hν zero_le_one hε hs)
    (fun k => ((physical_energy_root_posDef (n:=n) (M:=M) hν zero_le_one hε hs).eigenvalues_pos k).le) hν
    (fun y => ?_) x
  rw [physical_energy_root_square,dotProduct_comm (_ *ᵥ y) y,physicalHartree]
  have := physical_hartree_coercive (ν:=ν) zero_le_one hε
    (fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1 i).1.le) y
  have e : y ⬝ᵥ y=∑ i,y i^2 := by simp [dotProduct,sq]
  rw [e]
  exact this

theorem hroot_shift (x : Field n M) :
    |(((hartreeEnergyRoot n M hν zero_le_one hε hs)*(hartreeEnergyRoot n M hν zero_le_one hε hs)-
      freeRoot n M hν*freeRoot n M hν) *ᵥ x) ⬝ᵥ x| ≤ 3*ε*(1/ν^2)*(x ⬝ᵥ x) := by
  unfold freeRoot
  rw [physical_energy_root_square,physical_energy_root_square,sub_mulVec,sub_dotProduct,
    dotProduct_comm,dotProduct_comm (_ *ᵥ x),physicalHartree,physicalHartree,hartree_bilinear,
    hartree_bilinear]
  have hv := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  set v := hartreeProfile n M hν zero_le_one hε hs
  rw [show ∀ a b c : ℝ,a+c-(b+c)=a-b from fun a b c => by ring,← sum_sub_distrib]
  rw [show (∑ i,((ν^2+3*ε*v i)*x i*x i-(ν^2+3*0*hartreeProfile n M hν zero_le_one le_rfl (zero_stiff hν) i)*x i*x i))=
    ∑ i,3*ε*v i*(x i*x i) from sum_congr rfl fun i _ => by ring]
  rw [abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hv i).1.le) (mul_self_nonneg _))]
  unfold dotProduct
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := (hv i).2
  have : 3*ε*v i ≤ 3*ε*(1/ν^2) := by gcongr
  nlinarith [mul_self_nonneg (x i)]

/-- **The skew parts differ by `Cε`**: `|(U_ε-U_0)x|²≤(3ε/(2ν³))²|x|²`. -/
theorem root_shift_op (x : Field n M) :
    ((hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν) *ᵥ x) ⬝ᵥ
      ((hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν) *ᵥ x) ≤
      (3*ε*(1/ν^2)/(2*ν))^2*(x ⬝ᵥ x) :=
  root_lipschitz (hroot_symm hν zero_le_one hε hs) (hroot_symm hν zero_le_one le_rfl (zero_stiff hν)) hν
    (hroot_lower hν hε hs) (hroot_lower hν le_rfl (zero_stiff hν)) (hroot_shift hν hε hs) x

/-- The constant `3ε/(2ν³)`. -/
def rootShiftC (ν ε : ℝ) : ℝ := 3*ε*(1/ν^2)/(2*ν)

theorem rootPert_leg {X : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ x : Field n M,(X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ c^2*(x ⬝ᵥ x)) {j : ℕ} (l : Fin j) (Z : Ten J j) :
    ‖legOp (rootPert X) l Z‖ ≤ c*‖Z‖ := by
  refine norm_legOp_le _ l hc (fun v => ?_) Z
  have h1 := hX (fun i => v (Sum.inl i))
  have h2 := hX (fun i => v (Sum.inr i))
  simp only [dotProduct,mulVec] at h1 h2
  simp only [rootPert,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,zero_apply,zero_mul,sum_const_zero,zero_add,add_zero,neg_apply,neg_mul,sum_neg_distrib,
    neg_sq]
  simp only [sq] at *
  linarith

omit [NeZero M] in
theorem driftT_split {U U₀ : Matrix I I ℝ} (hu : Uᵀ=U) (hu₀ : U₀ᵀ=U₀) :
    (energyDriftMatrix U)ᵀ=(freeDrift U₀)ᵀ+rootPert (U-U₀)-faceGamma := by
  rw [energyDriftMatrix,freeDrift,rootPert,faceGamma,fromBlocks_transpose,fromBlocks_transpose,
    fromBlocks_add,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]
  simp only [transpose_zero,transpose_neg,hu,hu₀,diagonal_transpose,neg_zero,add_zero]
  congr 1 <;> abel

theorem cSum_free_split {U U₀ : Matrix I I ℝ} (hu : Uᵀ=U) (hu₀ : U₀ᵀ=U₀) {j : ℕ} (Z : Ten J j) :
    cSum (freeDrift U₀)ᵀ Z=cSum (energyDriftMatrix U)ᵀ Z-∑ l,legOp (rootPert (U-U₀)) l Z+
      ∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z := by
  rw [driftT_split hu hu₀]
  simp only [cSum,ContinuousLinearMap.sum_apply,sub_eq_add_neg,legOp_add,ContinuousLinearMap.add_apply,
    sum_add_distrib]
  have : ∀ (A : Matrix J J ℝ) (l : Fin j),legOp (-A) l Z=-(legOp A l Z) := by
    intro A l
    rw [show -A=(-1:ℝ) • A by simp,legOp_smul]; simp
  simp only [this,sum_neg_distrib]
  abel

/-- **le:gr-layer, the `C_j^0` bound**:
`‖C_j^0Z‖≤‖C_jZ‖+j(3ε/(2ν³))‖Z‖+√j(‖Z‖‖C_jZ‖)^{1/2}`. -/
theorem gr_layer_free (hn : 0<n) {j : ℕ} (Z : Ten J j) :
    ‖cSum (freeDrift (freeRoot n M hν))ᵀ Z‖ ≤
      ‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖+
      j*rootShiftC ν ε*‖Z‖+Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖) := by
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hu₀ : (freeRoot n M hν)ᵀ=freeRoot n M hν := hroot_symm (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  rw [cSum_free_split hu hu₀]
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hD : ‖∑ l,legOp (rootPert (hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν)) l Z‖ ≤
      j*rootShiftC ν ε*‖Z‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun l _ => rootPert_leg hc (root_shift_op hν hε hs) l Z).trans ?_
    simp [mul_assoc]
  have hG : ‖∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖ ≤
      Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖) :=
    (norm_sum_le _ _).trans ((sum_le_sqrt_card _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gr_layer_first hn hu Z)) (Real.sqrt_nonneg _)))
  have h3 := norm_add_le (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z-
    ∑ l,legOp (rootPert (hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν)) l Z)
    (∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z)
  have h4 := norm_sub_le (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)
    (∑ l,legOp (rootPert (hartreeEnergyRoot n M hν zero_le_one hε hs-freeRoot n M hν)) l Z)
  linarith

/-- **le:gr-layer, the `C_j^0` bound under the coarse input**
`‖Z‖+√n‖C_jZ‖≤F`: `‖C_j^0Z‖≤F/√n+j(3ε/(2ν³))F+√jFn^{-1/4}`. -/
theorem gr_layer_free_coarse (hn : 0<n) {j : ℕ} (Z : Ten J j) {F : ℝ}
    (hF : ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F) :
    ‖cSum (freeDrift (freeRoot n M hν))ᵀ Z‖ ≤
      F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ := by
  set a := ‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have ha : a ≤ F/Real.sqrt n := by
    rw [le_div_iff₀ hsn]; nlinarith [norm_nonneg Z]
  have hz : ‖Z‖ ≤ F := by nlinarith [norm_nonneg (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)]
  have hF0 : 0 ≤ F := (norm_nonneg Z).trans hz
  have hq : Real.sqrt (‖Z‖*a) ≤ F*(Real.sqrt (Real.sqrt n))⁻¹ := by
    have e : (F*(Real.sqrt (Real.sqrt n))⁻¹)^2=F*(F/Real.sqrt n) := by
      rw [mul_pow,inv_pow,Real.sq_sqrt hsn.le]; ring
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [e]
    exact mul_le_mul hz ha (norm_nonneg _) hF0
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have := gr_layer_free hν hε hs hn Z
  calc _ ≤ a+j*rootShiftC ν ε*‖Z‖+Real.sqrt j*Real.sqrt (‖Z‖*a) := this
    _ ≤ F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*(F*(Real.sqrt (Real.sqrt n))⁻¹) := by gcongr
    _ = _ := by ring

end

end SlabHeat3D
