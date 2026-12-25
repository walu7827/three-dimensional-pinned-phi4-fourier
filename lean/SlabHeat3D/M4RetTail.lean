import SlabHeat3D.M4KerDecay
import SlabHeat3D.M4SrcSlabS
import SlabHeat3D.M4DirSlabEnds
import SlabHeat3D.M4DirMainSplit

/-!
# M4, le:dir-return: the weighted kernel tail is paid on the weighted legs

le:dir-return, proof: "the weighted kernel from `T_*` to `n` costs `CT_*^{-1/20}‖Y_h‖^2`, without
a factor `C^j`", `Y_h=S_{≠h}^{1/2}Z`, `½‖Y_h‖^2≤N^S`. Here, at one time:
`⟨retG(S_l)(t)Z,Z⟩≤12j‖A_t‖⟨𝒮Z,Z⟩+6j\,j‖S_l-S‖c^{j-1}‖Z‖^2` (`retG_tail_pt`), where
`A_t=K_{S_l}(t)U(t)^*` is the marked-leg kernel and `S≥½` the energy weight (`wLeg_tail`); the
second term is the switch of the unmarked legs from the local part `S_l` to `S` (`‖S_l-S‖=O(1/n)`).
Integrated over `[T,T']` (`retG_tail_int`), the first term is `12j(∫_T^{T'}‖A_t‖)N^S`, absorbed by
the margin `ξjN^S` once `T` is large.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section gen
variable {X : Type} [Fintype X] [DecidableEq X]

theorem bil_one_sqX (y : X → ℝ) : bil (1 : Matrix X X ℝ) y y=∑ x,y x^2 := by
  rw [bil_dot]; simp [dotProduct,sq]

theorem bil_le_opn (A : Matrix X X ℝ) (y : X → ℝ) : bil A y y ≤ bil (‖A‖ • (1 : Matrix X X ℝ)) y y := by
  have h := opn_bil_gen A y y
  have e : bil (‖A‖ • (1 : Matrix X X ℝ)) y y=‖A‖*∑ x,y x^2 := by
    rw [bil_dot,smul_mulVec,dotProduct_smul,smul_eq_mul,← bil_dot,bil_one_sqX]
  rw [e]; linarith [(abs_le.1 h).2]

omit [DecidableEq X] in
theorem bil_smul_eq (c : ℝ) (A : Matrix X X ℝ) (y : X → ℝ) : bil (c • A) y y=c*bil A y y := by
  rw [bil_dot,bil_dot,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem bil_one_le_two {S : Matrix X X ℝ} (h : (S-(1/2:ℝ) • (1 : Matrix X X ℝ)).PosSemidef) (y : X → ℝ) :
    bil (1 : Matrix X X ℝ) y y ≤ bil ((2:ℝ) • S) y y := by
  have h0 := bil_psd_nonneg h y
  have e : bil (S-(1/2:ℝ) • (1 : Matrix X X ℝ)) y y=bil S y y-(1/2)*bil 1 y y := by
    rw [bil_dot,bil_dot,bil_dot,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [bil_smul_eq]; linarith
end gen

variable {J : Type} [Fintype J] [DecidableEq J] {j : ℕ}

theorem wLeg_self (S : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    wLeg S h S Z=inner ℝ (prodOp (fun _ => S) Z) Z := by
  unfold wLeg
  rw [← ContinuousLinearMap.comp_apply,← prodOp_update_eq,update_eq_self_iff.2 rfl]

theorem wLeg_eq (S A : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    wLeg S h A Z=inner ℝ (prodOp (update (fun _ => S) h A) Z) Z := by
  unfold wLeg
  rw [← ContinuousLinearMap.comp_apply,← prodOp_update_eq]

/-- **One marked leg, paid on the weighted legs**: `⟨S_{≠h}A_h⟩_Z≤2‖A‖⟨𝒮Z,Z⟩` for `S≥½`. -/
theorem wLeg_tail {S : Matrix J J ℝ} (hS : S.PosSemidef) (hS2 : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (A : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    wLeg S h A Z ≤ 2*‖A‖*inner ℝ (prodOp (fun _ => S) Z) Z := by
  have h1 := wLeg_mono_bil hS (bil_le_opn A) h Z
  have h2 := wLeg_mono_bil hS (X:=‖A‖ • (1 : Matrix J J ℝ)) (P:=(2*‖A‖) • S) (fun y => by
    rw [bil_smul_eq,bil_smul_eq]
    have := mul_le_mul_of_nonneg_left (bil_one_le_two hS2 y) (norm_nonneg A)
    rw [bil_smul_eq] at this; linarith) h Z
  rw [wLeg_smul,wLeg_smul,wLeg_self] at h2
  rw [wLeg_smul] at h1
  linarith

/-- **The return kernel at one time, paid on the weighted legs.** -/
theorem retG_tail_pt {S Sl A : Matrix J J ℝ} (hS : S.PosSemidef) (hS2 : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hSn : ‖S‖ ≤ c) (hSl : ‖Sl‖ ≤ c) (hA : ‖A‖ ≤ c) (Z : Ten J j) :
    inner ℝ (((6:ℝ) • ∑ h : Fin j,prodOp (update (fun _ => Sl) h A)) Z) Z ≤
      6*(j*(2*‖A‖*inner ℝ (prodOp (fun _ => S) Z) Z))+6*(j*(j*‖Sl-S‖*c^(j-1)*‖Z‖^2)) := by
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,real_inner_smul_left,sum_inner]
  have key : ∀ h : Fin j,inner ℝ (prodOp (update (fun _ => Sl) h A) Z) Z ≤
      2*‖A‖*inner ℝ (prodOp (fun _ => S) Z) Z+j*‖Sl-S‖*c^(j-1)*‖Z‖^2 := fun h => by
    have hb : ∀ (T : Matrix J J ℝ),‖T‖ ≤ c → ∀ h',‖update (fun _ => T) h A h'‖ ≤ c := fun T hT h' => by
      by_cases e : h'=h
      · subst e; simpa using hA
      · simpa [update_of_ne e] using hT
    have hd := prodOp_sub_norm _ _ hc (hb Sl hSl) (hb S hSn) Z
    have hsum : (∑ h',‖update (fun _ => Sl) h A h'-update (fun _ => S) h A h'‖) ≤ j*‖Sl-S‖ := by
      calc (∑ h',‖update (fun _ => Sl) h A h'-update (fun _ => S) h A h'‖) ≤ ∑ _h' : Fin j,‖Sl-S‖ :=
            sum_le_sum fun h' _ => by
              by_cases e : h'=h
              · subst e; simp
              · simp [update_of_ne e]
        _ = j*‖Sl-S‖ := by simp
    have e : inner ℝ (prodOp (update (fun _ => Sl) h A) Z) Z=inner ℝ (prodOp (update (fun _ => S) h A) Z) Z+
        inner ℝ (prodOp (update (fun _ => Sl) h A) Z-prodOp (update (fun _ => S) h A) Z) Z := by
      rw [inner_sub_left]; ring
    have hcs := real_inner_le_norm (prodOp (update (fun _ => Sl) h A) Z-prodOp (update (fun _ => S) h A) Z) Z
    have hc1 : 0 ≤ c^(j-1) := pow_nonneg hc _
    have h3 : ‖prodOp (update (fun _ => Sl) h A) Z-prodOp (update (fun _ => S) h A) Z‖*‖Z‖ ≤
        j*‖Sl-S‖*c^(j-1)*‖Z‖^2 := by
      have := mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum hc1) (norm_nonneg Z))) (norm_nonneg Z)
      nlinarith
    have h4 := wLeg_tail hS hS2 A h Z
    rw [wLeg_eq] at h4
    linarith
  have := sum_le_sum fun h (_ : h ∈ univ) => key h
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at this
  nlinarith

/-- **The return kernel over `[T,T']`, paid on the weighted legs.** -/
theorem retG_tail_int {S Sl Dt : Matrix J J ℝ} {I : Type} [Fintype I] [DecidableEq I] (Ur : Matrix I I ℝ)
    (hS : S.PosSemidef) (hS2 : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    {c T T' : ℝ} (hTT : T ≤ T') (hc : 0 ≤ c) (hSn : ‖S‖ ≤ c) (hSl : ‖Sl‖ ≤ c) (i : ℕ)
    (Gr : ℝ → Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)) (hGc : Continuous Gr)
    (A : ℝ → Matrix J J ℝ) (hG : ∀ t,Gr t=(6:ℝ) • ∑ h : Fin (2*i+4),prodOp (update (fun _ => Sl) h (A t)))
    (gA : ℝ → ℝ) (hgc : Continuous gA) (hA : ∀ t ∈ Set.Icc T T',‖A t‖ ≤ gA t ∧ gA t ≤ c) (Z : Ten J (2*i+4)) :
    inner ℝ ((∫ t in T..T',Gr t) Z) Z ≤
      12*(2*i+4:ℕ)*(∫ t in T..T',gA t)*inner ℝ (prodOp (fun _ => S) Z) Z+
        (T'-T)*(6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-S‖*c^(2*i+4-1)*‖Z‖^2))) := by
  have hint : IntervalIntegrable Gr MeasureTheory.volume T T' := hGc.intervalIntegrable _ _
  have e1 : (∫ t in T..T',Gr t) Z=∫ t in T..T',Gr t Z := ContinuousLinearMap.intervalIntegral_apply hint Z
  have e2 : inner ℝ (∫ t in T..T',Gr t Z) Z=∫ t in T..T',inner ℝ (Gr t Z) Z := by
    have := ((innerSL ℝ Z).intervalIntegral_comp_comm
      ((hGc.clm_apply (continuous_const (y:=Z))).intervalIntegrable (μ:=MeasureTheory.volume) T T'))
    simp only [innerSL_apply_apply] at this
    rw [real_inner_comm,← this]; exact intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
  rw [e1,e2]
  have cN : Continuous fun t => inner ℝ (Gr t Z) Z := (hGc.clm_apply (continuous_const (y:=Z))).inner continuous_const
  have hb : ∀ t ∈ Set.Icc T T',inner ℝ (Gr t Z) Z ≤
      6*((2*i+4:ℕ)*(2*gA t*inner ℝ (prodOp (fun _ => S) Z) Z))+6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-S‖*c^(2*i+4-1)*‖Z‖^2)) :=
    fun t ht => by
      have h := retG_tail_pt (j:=2*i+4) (A:=A t) hS hS2 hc hSn hSl ((hA t ht).1.trans (hA t ht).2) Z
      rw [← hG] at h
      have hN : 0 ≤ inner ℝ (prodOp (fun _ => S) Z) Z := by
        have := wLeg_mono_bil (j:=2*i+4) hS (X:=0) (P:=S) (fun y => by
          rw [bil_dot]; simpa [← bil_dot] using bil_psd_nonneg hS y) ⟨0,by omega⟩ Z
        rwa [wLeg_self,show (0 : Matrix J J ℝ)=(0:ℝ) • 0 by simp,wLeg_smul,zero_mul] at this
      have : 6*((2*i+4:ℕ)*(2*‖A t‖*inner ℝ (prodOp (fun _ => S) Z) Z)) ≤
          6*((2*i+4:ℕ)*(2*gA t*inner ℝ (prodOp (fun _ => S) Z) Z)) := by
        have := (hA t ht).1; gcongr
      linarith
  have c1 : Continuous fun t => 6*((2*i+4:ℕ)*(2*gA t*inner ℝ (prodOp (fun _ => S) Z) Z)) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hTT (cN.intervalIntegrable (μ:=MeasureTheory.volume) T T')
    ((c1.add (continuous_const (y:=6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-S‖*c^(2*i+4-1)*‖Z‖^2))))).intervalIntegrable
      (μ:=MeasureTheory.volume) T T') hb
  refine hmono.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  have e3 : (fun t => 6*((2*i+4:ℕ)*(2*gA t*inner ℝ (prodOp (fun _ => S) Z) Z)))=
      fun t => (12*(2*i+4:ℕ)*inner ℝ (prodOp (fun _ => S) Z) Z)*gA t := by funext t; ring
  rw [e3,intervalIntegral.integral_const_mul]; ring

end
end SlabHeat3D
