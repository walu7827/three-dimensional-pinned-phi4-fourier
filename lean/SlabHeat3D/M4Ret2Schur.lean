import SlabHeat3D.M4Ret2Leg
import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.M4Ret2FrzS
import SlabHeat3D.M4Ret2Face
import SlabHeat3D.M4RetOldS
import SlabHeat3D.MixedLagBound

/-!
# M4, le:dir-return second line: a weight change inside the kernel costs its maximal entry

directional.tex, proof of le:dir-return: "after inserting one output `S` between physical columns
the integrable maximal entry `Cϱ(t)` persists". For the entrywise cube,
`L^{∘3}-L'^{∘3}=(L-L')∘(L∘L+L∘L'+L'∘L')`; by the Schur test, with row and column square sums
`\le‖L‖^2`, `‖L^{∘3}-L'^{∘3}‖\le\frac32\,m\,(‖L‖^2+‖L'‖^2)` when every entry of `L-L'` is at most `m`
(`cube_diff_entry`). Only one factor is an entry, so a decaying maximal entry of the weight change
makes its cost integrable in time instead of proportional to the cut `T`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem row_sq_le (L : Matrix I I ℝ) (x : I) : ∑ y,L x y^2 ≤ ‖L‖^2 := by
  have := col_sq_le Lᵀ x
  rwa [opn_tr] at this

/-- **The entrywise cube difference by the maximal entry of the difference.** -/
theorem cube_diff_entry (L L' : Matrix I I ℝ) {m : ℝ} (hm : ∀ x y,|(L-L') x y| ≤ m) :
    ‖cubeM L-cubeM L'‖ ≤ (3/2)*m*(‖L‖^2+‖L'‖^2) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm (Classical.arbitrary _) (Classical.arbitrary _))
  set N := cubeM L-cubeM L'
  have hN : ∀ x y,|N x y| ≤ (3/2)*m*(L x y^2+L' x y^2) := by
    intro x y
    have e : N x y=(L-L') x y*(L x y*L x y+L x y*L' x y+L' x y*L' x y) := by
      simp only [N,cube_sub,hadamard_apply,add_apply]
    rw [e,abs_mul]
    have h1 : |L x y*L x y+L x y*L' x y+L' x y*L' x y| ≤ (3/2)*(L x y^2+L' x y^2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (L x y-L' x y),sq_nonneg (L x y+L' x y)]
    calc |(L-L') x y| * |L x y*L x y+L x y*L' x y+L' x y*L' x y| ≤ m*((3/2)*(L x y^2+L' x y^2)) :=
          mul_le_mul (hm x y) h1 (abs_nonneg _) hm0
      _ = _ := by ring
  set R := (3/2)*m*(‖L‖^2+‖L'‖^2)
  have hR : 0 ≤ R := by positivity
  have hrow : ∀ x,∑ y,|N x y| ≤ R := by
    intro x
    calc ∑ y,|N x y| ≤ ∑ y,(3/2)*m*(L x y^2+L' x y^2) := sum_le_sum fun y _ => hN x y
      _ = (3/2)*m*(∑ y,L x y^2+∑ y,L' x y^2) := by rw [← mul_sum,sum_add_distrib]
      _ ≤ R := mul_le_mul_of_nonneg_left (add_le_add (row_sq_le L x) (row_sq_le L' x)) (by positivity)
  have hcol : ∀ y,∑ x,|N x y| ≤ R := by
    intro y
    calc ∑ x,|N x y| ≤ ∑ x,(3/2)*m*(L x y^2+L' x y^2) := sum_le_sum fun x _ => hN x y
      _ = (3/2)*m*(∑ x,L x y^2+∑ x,L' x y^2) := by rw [← mul_sum,sum_add_distrib]
      _ ≤ R := mul_le_mul_of_nonneg_left (add_le_add (col_sq_le L y) (col_sq_le L' y)) (by positivity)
  refine mat_norm_of_vec N hR fun v => ?_
  have := schur_rc N hR hrow hcol v
  calc ∑ x,(N *ᵥ v) x^2=∑ c,(∑ s,N c s*v s)^2 := rfl
    _ ≤ R*R*∑ c,v c^2 := this
    _ = R^2*∑ x,v x^2 := by ring

local notation "J" => SlabCoord I

/-- **Changing the weight inside the kernel, by the maximal entry of the change** (cf. `retW_wdiff`,
which pays `‖S-S_1‖` in operator norm): if every entry of `\mathrm{line}_A((S-S_1)E)` is at most `m`,
`‖K(SE)E^T-K(S_1E)E^T‖\le3m(a^2σ)^2`. -/
theorem retW_wdiff_entry {A : Matrix I I ℝ} {S S₁ E : Matrix J J ℝ} {a σ m : ℝ} (hσ : 0 ≤ σ)
    (hA : ‖A‖ ≤ a) (hS : ‖S‖ ≤ σ) (hS₁ : ‖S₁‖ ≤ σ) (hE : ‖E‖ ≤ 1)
    (hm : ∀ x y,|lineM A ((S-S₁)*E) x y| ≤ m) :
    ‖kerM A (S*E)*Eᵀ-kerM A (S₁*E)*Eᵀ‖ ≤ 3*m*(a^2*σ)^2 := by
  have hX : ‖S*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hY : ‖S₁*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS₁ hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hL : ‖lineM A (S*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hX (norm_nonneg _) (by positivity))
  have hL' : ‖lineM A (S₁*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hY (norm_nonneg _) (by positivity))
  have hd : ∀ x y,|(lineM A (S*E)-lineM A (S₁*E)) x y| ≤ m := by
    intro x y; rw [lineM_sub,← Matrix.sub_mul]; exact hm x y
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hd (Classical.arbitrary _) (Classical.arbitrary _))
  rw [← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]
  refine (mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_
  rw [ker_sub]
  refine (sandwich_norm _).trans ((cube_diff_entry _ _ hd).trans ?_)
  have q : 0 ≤ a^2*σ := by positivity
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hL 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hL' 2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0:ℝ) ≤ (3/2)*m)]

theorem physL1_nonneg' (U : Matrix I I ℝ) (w : J → ℝ) : 0 ≤ physL1 U w := by
  unfold physL1; positivity

theorem driftT_mulVec_inl (U : Matrix I I ℝ) (hU : Uᵀ=U) (w : J → ℝ) (l : I) :
    ((energyDriftMatrix U)ᵀ *ᵥ w) (Sum.inl l)=-(U *ᵥ fun u => w (Sum.inr u)) l := by
  simp only [energyDriftMatrix,fromBlocks_transpose,transpose_zero,transpose_neg,hU,diagonal_transpose,
    mulVec,dotProduct,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,zero_apply,zero_mul,
    sum_const_zero,zero_add,neg_apply,neg_mul,sum_neg_distrib]

theorem driftT_mulVec_inr (U : Matrix I I ℝ) (hU : Uᵀ=U) (w : J → ℝ) (l : I) :
    ((energyDriftMatrix U)ᵀ *ᵥ w) (Sum.inr l)=(U *ᵥ fun u => w (Sum.inl u)) l-friction l*w (Sum.inr l) := by
  simp only [energyDriftMatrix,fromBlocks_transpose,transpose_zero,transpose_neg,hU,diagonal_transpose,
    mulVec,dotProduct,Fintype.sum_sum_type,fromBlocks_apply₂₁,fromBlocks_apply₂₂,neg_apply,diagonal_apply,
    neg_mul,ite_mul,zero_mul,sum_neg_distrib,sum_ite_eq,mem_univ,if_true]
  ring

theorem drift_mulVec_inl (U : Matrix I I ℝ) (w : J → ℝ) (l : I) :
    (energyDriftMatrix U *ᵥ w) (Sum.inl l)=(U *ᵥ fun u => w (Sum.inr u)) l := by
  simp only [energyDriftMatrix,mulVec,dotProduct,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    zero_apply,zero_mul,sum_const_zero,zero_add]

theorem drift_mulVec_inr (U : Matrix I I ℝ) (w : J → ℝ) (l : I) :
    (energyDriftMatrix U *ᵥ w) (Sum.inr l)=-(U *ᵥ fun u => w (Sum.inl u)) l-friction l*w (Sum.inr l) := by
  simp only [energyDriftMatrix,mulVec,dotProduct,Fintype.sum_sum_type,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    neg_apply,diagonal_apply,neg_mul,ite_mul,zero_mul,sum_neg_distrib,sum_ite_eq,mem_univ,if_true]
  ring

theorem sum_abs_mulVec_le (K : Matrix I I ℝ) {κ : ℝ} (hK : ∀ u,∑ l,|K l u| ≤ κ) (v : I → ℝ) :
    ∑ l,|(K *ᵥ v) l| ≤ κ*∑ u,|v u| := by
  calc ∑ l,|(K *ᵥ v) l| ≤ ∑ l,∑ u,|K l u| * |v u| := sum_le_sum fun l _ =>
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    _ = ∑ u,(∑ l,|K l u|) * |v u| := by rw [sum_comm]; exact sum_congr rfl fun u _ => by rw [sum_mul]
    _ ≤ ∑ u,κ * |v u| := sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hK u) (abs_nonneg _)
    _ = κ*∑ u,|v u| := by rw [mul_sum]

/-- **The drift and its transpose act on physical coefficients with finite range**:
`physL1(Bw),physL1(B^Tw)\le(κ_K+3)\,physL1(w)` when the columns of `U^2` have absolute sums `\le κ_K`. -/
theorem physL1_drift (U : Matrix I I ℝ) (hU : Uᵀ=U) {κK : ℝ} (hκ : 0 ≤ κK) (hK : ∀ u,∑ l,|(U*U) l u| ≤ κK)
    (w : J → ℝ) :
    physL1 U ((energyDriftMatrix U)ᵀ *ᵥ w) ≤ (κK+3)*physL1 U w ∧
      physL1 U (energyDriftMatrix U *ᵥ w) ≤ (κK+3)*physL1 U w := by
  set c := U *ᵥ fun u => w (Sum.inl u)
  set d := fun l => w (Sum.inr l)
  have hf : ∀ l,|friction (n:=n) (M:=M) l| ≤ 2 := fun l => by
    have := friction_le_two (n:=n) (M:=M) l; rw [abs_of_nonneg this.1]; exact this.2
  have Sc : ∑ l,|c l|+∑ l,|d l|=physL1 U w := rfl
  have hd0 : 0 ≤ ∑ l,|d l| := by positivity
  have hc0 : 0 ≤ ∑ l,|c l| := by positivity
  have fric : ∀ l,|friction (n:=n) (M:=M) l*d l| ≤ 2*|d l| := fun l => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf l) (abs_nonneg _)
  have a1 : ∑ l,|((U*U) *ᵥ d) l| ≤ κK*∑ l,|d l| := sum_abs_mulVec_le (U*U) hK d
  constructor
  · have e1 : (U *ᵥ fun u => ((energyDriftMatrix U)ᵀ *ᵥ w) (Sum.inl u))=-((U*U) *ᵥ d) := by
      have : (fun u => ((energyDriftMatrix U)ᵀ *ᵥ w) (Sum.inl u))=-(U *ᵥ d) := by
        funext u; rw [driftT_mulVec_inl U hU]; rfl
      rw [this,mulVec_neg,mulVec_mulVec]
    have e2 : ∀ l,((energyDriftMatrix U)ᵀ *ᵥ w) (Sum.inr l)=c l-friction l*d l := fun l => driftT_mulVec_inr U hU w l
    unfold physL1
    rw [e1]
    simp only [e2,Pi.neg_apply,abs_neg]
    have a2 : ∑ l,|c l-friction l*d l| ≤ ∑ l,|c l|+2*∑ l,|d l| := by
      calc ∑ l,|c l-friction l*d l| ≤ ∑ l,(|c l|+2*|d l|) := sum_le_sum fun l _ =>
            (abs_sub _ _).trans (add_le_add le_rfl (fric l))
        _ = _ := by rw [sum_add_distrib,mul_sum]
    have Sc' : ∑ l,|(U *ᵥ fun u => w (Sum.inl u)) l|+∑ l,|w (Sum.inr l)|=∑ l,|c l|+∑ l,|d l| := rfl
    rw [Sc']; nlinarith
  · have e1 : (U *ᵥ fun u => (energyDriftMatrix U *ᵥ w) (Sum.inl u))=(U*U) *ᵥ d := by
      have : (fun u => (energyDriftMatrix U *ᵥ w) (Sum.inl u))=U *ᵥ d := by
        funext u; rw [drift_mulVec_inl U]
      rw [this,mulVec_mulVec]
    have e2 : ∀ l,(energyDriftMatrix U *ᵥ w) (Sum.inr l)=-c l-friction l*d l := fun l => drift_mulVec_inr U w l
    unfold physL1
    rw [e1]
    simp only [e2]
    have a2 : ∑ l,|-c l-friction l*d l| ≤ ∑ l,|c l|+2*∑ l,|d l| := by
      calc ∑ l,|-c l-friction l*d l| ≤ ∑ l,(|c l|+2*|d l|) := sum_le_sum fun l _ =>
            (abs_sub _ _).trans (add_le_add (by rw [abs_neg]) (fric l))
        _ = _ := by rw [sum_add_distrib,mul_sum]
    have Sc' : ∑ l,|(U *ᵥ fun u => w (Sum.inl u)) l|+∑ l,|w (Sum.inr l)|=∑ l,|c l|+∑ l,|d l| := rfl
    rw [Sc']; nlinarith

theorem physL1_pow (U : Matrix I I ℝ) (hU : Uᵀ=U) {κK : ℝ} (hκ : 0 ≤ κK) (hK : ∀ u,∑ l,|(U*U) l u| ≤ κK)
    (w : J → ℝ) : ∀ h : ℕ,
    physL1 U (((energyDriftMatrix U)ᵀ)^h *ᵥ w) ≤ (κK+3)^h*physL1 U w ∧
      physL1 U ((energyDriftMatrix U)^h *ᵥ w) ≤ (κK+3)^h*physL1 U w
  | 0 => by simp
  | h+1 => by
      obtain ⟨i1,i2⟩ := physL1_pow U hU hκ hK w h
      have hb : 0 ≤ κK+3 := by linarith
      constructor
      · rw [pow_succ',← mulVec_mulVec]
        refine ((physL1_drift U hU hκ hK _).1).trans ?_
        rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left i1 hb
      · rw [pow_succ',← mulVec_mulVec]
        refine ((physL1_drift U hU hκ hK _).2).trans ?_
        rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left i2 hb

theorem physL1_posRow (U : Matrix I I ℝ) (hU : Uᵀ=U) (hinv : U*U⁻¹=1) (x : I) :
    physL1 U (energyPositionRow U⁻¹ x)=1 := by
  have hi : U⁻¹ᵀ=U⁻¹ := by rw [transpose_nonsing_inv,hU]
  unfold physL1 energyPositionRow
  simp only [Sum.elim_inl,Sum.elim_inr,abs_zero,sum_const_zero,add_zero]
  have e : ∀ l,(U *ᵥ U⁻¹ x) l=if l=x then 1 else 0 := by
    intro l
    have : (U *ᵥ U⁻¹ x) l=(U*U⁻¹) l x := by
      simp only [mulVec,dotProduct,mul_apply]
      refine sum_congr rfl fun u _ => ?_
      rw [← transpose_apply U⁻¹ u x,hi]
    rw [this,hinv,one_apply]
  simp only [e]
  rw [sum_eq_single x (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem lineM_readAt (A : Matrix I I ℝ) (E : Matrix J J ℝ) (x y : I) : lineM A E x y=readAt A E x y := by
  simp only [lineM,readAt,mul_apply,rowsF,transpose_apply,sum_mul]
  rw [sum_comm]

/-- **The weight change `τδ_b(B^h)^TB^h` inside the kernel has an integrable maximal entry**:
`|\mathrm{line}_{U^{-1}}(τδ_b(B^h)^TB^hU(t))_{xy}|\le|τδ_b|(κ_K+3)^{2h}C_{\rm mix}(1+t)^{-14/13}` (`readS_decay`,
`physL1_pow`). -/
theorem hb_line_entry {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {C t : ℝ} (hc : 0<C) (ht : 0≤t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {κK : ℝ} (hκ : 0 ≤ κK)
    (hK : ∀ u,∑ l,|(hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs) l u| ≤ κK)
    (c : ℝ) (h : ℕ) (x y : I) :
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    |lineM U⁻¹ ((c • ((B^h)ᵀ*B^h))*oneLegMat U t) x y| ≤ |c| * ((κK+3)^(2*h)*(mixedCost44 ν C*markDecay t)) := by
  intro U B
  have hU : Uᵀ=U := energy_root_symm hν hε hs
  have hinv : U*U⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  rw [lineM_readAt,← flowMat_eq]
  refine (readS_decay hν hε hs hc ht decay _ x y).trans ?_
  have eX : (c • ((B^h)ᵀ*B^h))ᵀ *ᵥ energyPositionRow U⁻¹ x=
      c • ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)) := by
    rw [transpose_smul,transpose_mul,transpose_transpose,smul_mulVec,← mulVec_mulVec]
    congr 2
    simp only [B,transpose_pow,transpose_transpose]
  rw [eX]
  have hsm : physL1 U (c • ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)))=
      |c| * physL1 U ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)) := by
    unfold physL1
    simp only [Pi.smul_apply,smul_eq_mul]
    have : (U *ᵥ fun u => c*((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)) (Sum.inl u))=
        c • (U *ᵥ fun u => ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)) (Sum.inl u)) := by
      rw [← mulVec_smul]; rfl
    rw [this]
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,← mul_sum,mul_add]
  rw [hsm]
  have p1 := (physL1_pow U hU hκ hK (B^h *ᵥ energyPositionRow U⁻¹ x) h).2
  have p2 := (physL1_pow U hU hκ hK (energyPositionRow U⁻¹ x) h).1
  rw [physL1_posRow U hU hinv,mul_one] at p2
  have hb : 0 ≤ (κK+3)^h := by positivity
  have p3 : physL1 U ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x)) ≤ (κK+3)^(2*h) := by
    calc _ ≤ (κK+3)^h*physL1 U (B^h *ᵥ energyPositionRow U⁻¹ x) := p1
      _ ≤ (κK+3)^h*(κK+3)^h := mul_le_mul_of_nonneg_left p2 hb
      _ = _ := by rw [← pow_add]; ring_nf
  have hm : 0 ≤ mixedCost44 ν C*markDecay t :=
    mul_nonneg (mixed_cost_pos hc).le (mark_decay_pos ht).le
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3 (abs_nonneg c)) hm
  calc _ = |c| * physL1 U ((energyDriftMatrix U)^h *ᵥ (B^h *ᵥ energyPositionRow U⁻¹ x))*(mixedCost44 ν C*markDecay t) := by ring
    _ ≤ _ := this.trans_eq (by ring)

/-- **Moving the weight change out of the frozen comparison.** If the return with weight `S_0` is within
`X` of a target, the return with `S` is within `X+39m_0(a^2σ)^2‖Y‖`, when the entries of
`\mathrm{line}_{U^{-1}}((S-S_0)U(t))` are at most `m_0(1+t)^{-14/13}`: no factor of the cut `T`. -/
theorem ret_weight_split {U : Matrix I I ℝ} (hsym : Uᵀ=U) {a σ m0 X T : ℝ} (hσ : 0 ≤ σ) (hm0 : 0 ≤ m0)
    (hT : 0 ≤ T) (hA : ‖U⁻¹‖ ≤ a) {S S₀ Z : Matrix J J ℝ} (hS : ‖S‖ ≤ σ) (hS₀ : ‖S₀‖ ≤ σ)
    (hD : ∀ t,0 ≤ t → t ≤ T → ∀ x y,|lineM U⁻¹ ((S-S₀)*oneLegMat U t) x y| ≤ m0*markDecay t)
    {j : ℕ} (i : Fin j) (Y : Ten J j)
    (hX : ‖legOp ((∫ t in (0:ℝ)..T,kerM U⁻¹ (S₀*oneLegMat U t)*(oneLegMat U t)ᵀ)-Z) i Y‖ ≤ X) :
    ‖legOp ((∫ t in (0:ℝ)..T,kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ)-Z) i Y‖ ≤
      X+39*m0*(a^2*σ)^2*‖Y‖ := by
  set F := fun t => kerM U⁻¹ (S*oneLegMat U t)*(oneLegMat U t)ᵀ
  set F₀ := fun t => kerM U⁻¹ (S₀*oneLegMat U t)*(oneLegMat U t)ᵀ
  have cF : Continuous F := mcont_continuous (retW_mcont _ S (oneLeg_mcont U))
  have cF₀ : Continuous F₀ := mcont_continuous (retW_mcont _ S₀ (oneLeg_mcont U))
  have hsplit : (∫ t in (0:ℝ)..T,F t)-Z=((∫ t in (0:ℝ)..T,F₀ t)-Z)+∫ t in (0:ℝ)..T,(F t-F₀ t) := by
    rw [intervalIntegral.integral_sub (cF.intervalIntegrable _ _) (cF₀.intervalIntegrable _ _)]; abel
  have hpt : ∀ t ∈ Set.uIoc (0:ℝ) T,‖F t-F₀ t‖ ≤ 3*(m0*markDecay t)*(a^2*σ)^2 := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    exact retW_wdiff_entry hσ hA hS hS₀ (oneLeg_norm hsym ht.1.le) (hD t ht.1.le ht.2)
  set k := 3*m0*(a^2*σ)^2
  have hk : 0 ≤ k := by positivity
  set g := fun t:ℝ => k*(1+|t|)^(-((14:ℝ)/13))
  have cg : Continuous g := continuous_const.mul (Continuous.rpow_const
    (continuous_const.add continuous_abs) fun x => Or.inl (by positivity))
  have hint : ‖∫ t in (0:ℝ)..T,(F t-F₀ t)‖ ≤ 39*m0*(a^2*σ)^2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hT
      (Filter.Eventually.of_forall fun t ht => ?_) (cg.intervalIntegrable _ _)).trans ?_
    · have := hpt t (by rw [Set.uIoc_of_le hT]; exact ht)
      refine this.trans_eq ?_
      simp only [g,k,markDecay,abs_of_nonneg ht.1.le]; ring
    · simp only [g]
      rw [intervalIntegral.integral_const_mul]
      have := mul_le_mul_of_nonneg_left (markDecay_integral_le hT) hk
      refine this.trans_eq ?_
      simp only [k]; ring
  rw [hsplit,legOp_add]
  refine (norm_add_le _ _).trans (add_le_add hX ((legOp_opn _ _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right hint (norm_nonneg _)

end
end SlabHeat3D
