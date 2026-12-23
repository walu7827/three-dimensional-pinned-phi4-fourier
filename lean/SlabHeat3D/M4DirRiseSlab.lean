import SlabHeat3D.M4DirRise
import SlabHeat3D.M4DirFace
import SlabHeat3D.Local215Roots
import SlabHeat3D.SlabExponentialSum
import SlabHeat3D.M4RecSlab

/-!
# M4: the face weight through the rise on the physical slab (le:dir-face, first line)

`‖(D_κ)_r𝖱Z‖²≤C_d∑_{r'}‖(D_{κ'})_{r'}Z‖²` with `κ'=min(κ,t/2)`, `t` the decay rate of
`U^{-1}` (`roots_decay215`): "its position column is exponentially localized at the rise site,
so double the band and use the same bound on the momentum leg read at the previous level".
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

omit [NeZero M] in
/-- The depth is `1`-Lipschitz in the slab distance. -/
theorem endDepth_lip (i k : I) : (endDepth i.1:ℝ) ≤ endDepth k.1+slabDistance i k := by
  have h : ((k.1.val:ℤ)-i.1.val).natAbs ≤ slabSteps i k := by unfold slabSteps; omega
  unfold slabDistance endDepth
  have : min i.1.val (n-i.1.val) ≤ min k.1.val (n-k.1.val)+slabSteps i k := by
    have := k.1.isLt; have := i.1.isLt; omega
  exact_mod_cast this

/-- The face weight as a function on one-leg coordinates. -/
def depthW (κ : ℝ) (z : J) : ℝ := Real.exp (-κ*(endDepth (jSite z).1:ℝ))

theorem slotSq_depthW {j : ℕ} (κ : ℝ) (r : Fin j) (X : SlotArray J j) :
    slotSq (slotW (depthW κ) r X)=‖legOp (depthFace (n:=n) (M:=M) κ) r (WithLp.toLp 2 X)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun t _ => ?_
  rw [depthFace,legOp_diag_apply,Real.norm_eq_abs,sq_abs]
  rfl

/-- **The Schur bound for `ω_κ(u)A_{iu}/ω_{κ'}(p_i)`.** If `|A_{ik}|≤Le^{-t·dist}` and
`0≤κ'≤κ`, `κ'≤t/2`, the matrix has Schur constant `L(2(1+2/t))³`. -/
theorem depth_schur {A : Matrix I I ℝ} {t L κ κ' : ℝ} (ht : 0<t) (hL : 0 ≤ L)
    (hA : ∀ i k,|A i k| ≤ L*Real.exp (-t*slabDistance i k)) (hκ' : 0 ≤ κ') (hκκ : κ' ≤ κ) (hκt : κ' ≤ t/2)
    (z : I → ℝ) :
    ∑ w : J,(∑ i,(depthW κ w*energyPositionRow A i w/depthW κ' (Sum.inr i))*z i)^2 ≤
      (L*(2*(1+1/(t/2)))^3)^2*∑ i,z i^2 := by
  set S := L*(2*(1+1/(t/2)))^3
  have ht2 : 0<t/2 := by linarith
  let K : I → J → ℝ := fun i w => Sum.elim (fun k => L*Real.exp (-(t/2)*slabDistance i k)) (fun _ => 0) w
  refine schur_test _ K (by positivity) (fun i w => ?_) (fun w => ?_) (fun i => ?_) z
  · rcases w with k | k
    · simp only [K,Sum.elim_inl,energyPositionRow,depthW,jSite,Sum.elim_inr,id]
      rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),
        div_le_iff₀ (Real.exp_pos _)]
      have hd := endDepth_lip i k
      have hdist := slab_distance_nonneg i k
      have hk0 : (0:ℝ) ≤ endDepth k.1 := Nat.cast_nonneg _
      calc Real.exp (-κ*(endDepth k.1:ℝ))*|A i k| ≤ Real.exp (-κ*(endDepth k.1:ℝ))*(L*Real.exp (-t*slabDistance i k)) :=
            mul_le_mul_of_nonneg_left (hA i k) (Real.exp_pos _).le
        _ = L*Real.exp (-κ*(endDepth k.1:ℝ)-t*slabDistance i k) := by
            rw [sub_eq_add_neg,Real.exp_add,← neg_mul]; ring
        _ ≤ L*Real.exp (-(t/2)*slabDistance i k+-κ'*(endDepth i.1:ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL
            nlinarith
        _ = _ := by rw [Real.exp_add]; ring
    · simp [K,energyPositionRow]
  · rcases w with k | k
    · simp only [K,Sum.elim_inl]
      rw [← mul_sum]
      have := slab_exponential_sum (n:=n) (M:=M) k ht2
      simp_rw [show ∀ i,slabDistance i k=slabDistance k i from fun i => by
        unfold slabDistance; rw [slab_steps_symm]]
      exact mul_le_mul_of_nonneg_left this hL
    · simp only [K,Sum.elim_inr,sum_const_zero]; positivity
  · rw [Fintype.sum_sum_type]
    simp only [K,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (slab_exponential_sum i ht2) hL

/-- **le:dir-face, the rise step: a face weight on one output leg of `𝖱`.** There are `t>0` and
`S≥0` (from the decay of `U^{-1}`) such that on every physical slab, for `κ>0`,
`‖(D_κ)_r𝖱Z‖²≤(d+1)²(3S²ν^{-4}+dν^{-6})∑_{r'}‖(D_{κ'})_{r'}Z‖²`, `κ'=min(κ,t/2)`. -/
theorem rise_face_slab {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ S ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {κ : ℝ} (_ : 0<κ) (d : ℕ)
      (Z : Ten (SlabCoord (Site n M)) (d+1)) (r : Fin (d+3)),
      ‖legOp (depthFace (n:=n) (M:=M) κ) r (riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d Z)‖^2 ≤
        ((d:ℝ)+1)^2*(3*(S^2*(1/ν^2)^2)+d*(1/ν^2)^3)*
          ∑ r' : Fin (d+1),‖legOp (depthFace (n:=n) (M:=M) (min κ (t/2))) r' Z‖^2 := by
  obtain ⟨t,tp,L,lp,h⟩ := roots_decay215 hν
  refine ⟨t,tp,L*(2*(1+1/(t/2)))^3,by positivity,?_⟩
  intro n M _ ε hε hs κ hκ d Z r
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hκ' : 0 ≤ min κ (t/2) := le_min hκ.le (by linarith)
  have hA : ∀ z : Site n M → ℝ,(∑ i,((U⁻¹ᵀ *ᵥ z) i)^2) ≤ (1/ν^2)*∑ i,z i^2 := by
    intro z
    rw [(physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one hε hs).2.2]
    exact physical_energy_inverse_root_bound hν zero_le_one hε hs z
  have hB := fun z => depth_schur (n:=n) (M:=M) (A:=U⁻¹) tp lp.le (fun i k => (h n M hε hs i k).2) hκ'
    (min_le_left _ _) (min_le_right _ _) z
  have hωω : ∀ a : SlabCoord (Site n M),depthW κ a^2 ≤ depthW (min κ (t/2)) a^2 := by
    intro a
    unfold depthW
    have h0 : (0:ℝ) ≤ endDepth (jSite a).1 := Nat.cast_nonneg _
    have : -κ*(endDepth (jSite a).1:ℝ) ≤ -(min κ (t/2))*(endDepth (jSite a).1:ℝ) := by
      nlinarith [min_le_left κ (t/2)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr this) 2
  have key := slotW_raise (depthW κ) (depthW (min κ (t/2))) (fun a => (Real.exp_pos _).ne') hωω U⁻¹
    (by positivity) (by positivity) hA hB (WithLp.ofLp Z) r
  have e1 : riseL U⁻¹ d Z=WithLp.toLp 2 (slotRaise U⁻¹ (WithLp.ofLp Z)) := rfl
  rw [e1,← slotSq_depthW]
  refine key.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun r' _ => ?_
  rw [slotSq_depthW]


theorem depthFace_contract {j : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (r : Fin j) (V : Ten J j) :
    ‖legOp (depthFace (n:=n) (M:=M) κ) r V‖ ≤ ‖V‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun t _ => ?_
  rw [depthFace,legOp_diag_apply,norm_mul,mul_pow]
  have : ‖Real.exp (-κ*(endDepth (jSite (t r)).1:ℝ))‖^2 ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-κ*(endDepth (jSite (t r)).1:ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := (Nat.cast_nonneg (endDepth (jSite (t r)).1) : (0:ℝ) ≤ _); nlinarith)
    nlinarith [Real.exp_pos (-κ*(endDepth (jSite (t r)).1:ℝ))]
  nlinarith [sq_nonneg ‖V.ofLp t‖]

/-- **le:dir-face, first line.** Let `nC X=W+sX-nε𝖱Y-b_0G` (the recursion solved for `C_jX`,
`W` the time derivative), and let every layer of every leg of `Y` have norm `≤b`
(le:gr-layer at the previous level). Then
`√n‖(D_κ)_rC_jX‖≤(‖W‖+|s|‖X‖+|b_0|‖G‖)/√n+√nε·√(C_d(d+1)·2/(1-e^{-2κ'}))·b`. -/
theorem dir_face_first {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ S ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (_ : 0<n) {κ : ℝ} (_ : 0<κ)
      (d : ℕ) (X W G : Ten (SlabCoord (Site n M)) (d+3)) (Y : Ten (SlabCoord (Site n M)) (d+1)) (s b0 b : ℝ)
      (_ : (n:ℝ) • cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ X=
        W+s • X-((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d Y-b0 • G)
      (_ : ∀ (r' : Fin (d+1)) (l : Fin (n+1)),‖legOp (layerP (n:=n) (M:=M) l) r' Y‖ ≤ b) (r : Fin (d+3)),
      Real.sqrt n*‖legOp (depthFace (n:=n) (M:=M) κ) r
          (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ X)‖ ≤
        (‖W‖+(|s|)*‖X‖+(|b0|)*‖G‖)/Real.sqrt n+
          Real.sqrt n*ε*(Real.sqrt (((d:ℝ)+1)^2*(3*(S^2*(1/ν^2)^2)+d*(1/ν^2)^3)*
            (((d:ℝ)+1)*(2/(1-Real.exp (-2*min κ (t/2))))))*b) := by
  obtain ⟨t,tp,S,hS,rise⟩ := rise_face_slab hν
  refine ⟨t,tp,S,hS,?_⟩
  intro n M _ ε hε hs hn κ hκ d X W G Y s b0 b heq hY r
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set C := cSum (energyDriftMatrix U)ᵀ X
  set D := legOp (depthFace (n:=n) (M:=M) κ) r
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hκ' : 0 < min κ (t/2) := lt_min hκ (by linarith)
  have hb : 0 ≤ b := (norm_nonneg _).trans (hY 0 0)
  -- the rise term
  set Cd := ((d:ℝ)+1)^2*(3*(S^2*(1/ν^2)^2)+d*(1/ν^2)^3)
  set Cm := ((d:ℝ)+1)*(2/(1-Real.exp (-2*min κ (t/2))))
  have hq : Real.exp (-2*min κ (t/2))<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCd : 0 ≤ Cd := by positivity
  have hCm : 0 ≤ Cm := by
    have : 0<1-Real.exp (-2*min κ (t/2)) := by linarith
    positivity
  have hsum : ∑ r' : Fin (d+1),‖legOp (depthFace (n:=n) (M:=M) (min κ (t/2))) r' Y‖^2 ≤ Cm*b^2 := by
    refine (sum_le_sum fun r' _ => faceW_le hκ' r' Y (hY r')).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
  have hR : ‖D (riseL U⁻¹ d Y)‖ ≤ Real.sqrt (Cd*Cm)*b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (rise n M hε hs hκ d Y r).trans (by
      calc Cd*∑ r' : Fin (d+1),‖legOp (depthFace (n:=n) (M:=M) (min κ (t/2))) r' Y‖^2 ≤ Cd*(Cm*b^2) :=
            mul_le_mul_of_nonneg_left hsum hCd
        _ = Cd*Cm*b^2 := by ring)
  -- solve for `C X`
  have hC : C=(1/(n:ℝ)) • (W+s • X-((n:ℝ)*ε) • riseL U⁻¹ d Y-b0 • G) := by
    rw [← heq,smul_smul,div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),one_smul]
  have hD : ‖D C‖ ≤ (1/(n:ℝ))*(‖W‖+(|s|)*‖X‖+(n:ℝ)*ε*‖D (riseL U⁻¹ d Y)‖+(|b0|)*‖G‖) := by
    rw [hC,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [map_sub,map_sub,map_add,map_smul,map_smul,map_smul]
    have h1 := depthFace_contract (n:=n) (M:=M) hκ.le r W
    have h2 := depthFace_contract (n:=n) (M:=M) hκ.le r X
    have h3 := depthFace_contract (n:=n) (M:=M) hκ.le r G
    have hne : 0 ≤ (n:ℝ)*ε := by positivity
    calc ‖D W+s • D X-((n:ℝ)*ε) • D (riseL U⁻¹ d Y)-b0 • D G‖
        ≤ ‖D W‖+‖s • D X‖+‖((n:ℝ)*ε) • D (riseL U⁻¹ d Y)‖+‖b0 • D G‖ := by
          have a1 := norm_sub_le (D W+s • D X-((n:ℝ)*ε) • D (riseL U⁻¹ d Y)) (b0 • D G)
          have a2 := norm_sub_le (D W+s • D X) (((n:ℝ)*ε) • D (riseL U⁻¹ d Y))
          have a3 := norm_add_le (D W) (s • D X)
          linarith
      _ = ‖D W‖+(|s|)*‖D X‖+(n:ℝ)*ε*‖D (riseL U⁻¹ d Y)‖+(|b0|)*‖D G‖ := by
          rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hne]
      _ ≤ _ := by gcongr
  have hsq : Real.sqrt n*Real.sqrt n=(n:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnn : Real.sqrt n*(1/(n:ℝ))=1/Real.sqrt n := by
    rw [mul_one_div,div_eq_div_iff hn0 hsn.ne',one_mul,hsq]
  have hn2 : Real.sqrt n*(1/(n:ℝ))*(n:ℝ)=Real.sqrt n := by
    rw [mul_assoc,one_div_mul_cancel hn0,mul_one]
  calc Real.sqrt n*‖D C‖ ≤ Real.sqrt n*((1/(n:ℝ))*(‖W‖+(|s|)*‖X‖+(n:ℝ)*ε*‖D (riseL U⁻¹ d Y)‖+(|b0|)*‖G‖)) :=
        mul_le_mul_of_nonneg_left hD hsn.le
    _ = (‖W‖+(|s|)*‖X‖+(|b0|)*‖G‖)/Real.sqrt n+Real.sqrt n*ε*‖D (riseL U⁻¹ d Y)‖ := by
        have : Real.sqrt n*((1/(n:ℝ))*(‖W‖+(|s|)*‖X‖+(n:ℝ)*ε*‖D (riseL U⁻¹ d Y)‖+(|b0|)*‖G‖))=
          (Real.sqrt n*(1/(n:ℝ)))*(‖W‖+(|s|)*‖X‖+(|b0|)*‖G‖)+(Real.sqrt n*(1/(n:ℝ))*(n:ℝ))*ε*‖D (riseL U⁻¹ d Y)‖ := by ring
        rw [this,hn2,hnn]; ring
    _ ≤ _ := by
        gcongr

end
end SlabHeat3D
