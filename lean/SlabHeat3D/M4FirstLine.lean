import SlabHeat3D.M4ReadCut
import SlabHeat3D.M4RiseAdj
import SlabHeat3D.SlabReturnTail
import SlabHeat3D.FiniteFourthReturn
import SlabHeat3D.M4GradedIdentity
import SlabHeat3D.M4QDiag

/-!
# M4: the first line of le:gr-identities, the level-zero descent as `D_n`

growing.tex, le:gr-identities, first line `n𝖫_{2,4}Z_{0,0}=-b_0χD_nF`. The level `(0,0)` of the
recursion is `Z(r)=∫_0^re^{(r-u)A}χ(u)S_0\,du` with `A=n𝖢_4-s` on `Ten J 4` (`levGen`). Its legs
are the legs of the four-slot tensors of `D_n` after flattening `Fin 4→J≅(J×J)×(J×J)` (`flat`):
`n𝖢_4` is the four-leg harmonic generator (`toF_cSum`), so `e^{τn𝖢_4}` is its flow
(`toF_exp`), and the level tensor read through `𝖱_2X` is the time integral of the `D_n`
integrand with the time shift and the damping (`pair_level0`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin MeasureTheory intervalIntegral Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

section inter
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **An intertwining map intertwines the exponentials.** -/
theorem exp_inter (Φ : V →L[ℝ] W) (A : V →L[ℝ] V) (B : W →L[ℝ] W) (h : ∀ v,Φ (A v)=B (Φ v))
    (t : ℝ) (v : V) : Φ (NormedSpace.exp (t • A) v)=NormedSpace.exp (t • B) (Φ v) := by
  let g : ℝ → W := fun s => NormedSpace.exp ((-s) • B) (Φ (NormedSpace.exp (s • A) v))
  have hd : ∀ s,HasDerivAt g 0 s := by
    intro s
    have e1' := (hasDerivAt_exp_smul_const A s).clm_apply (hasDerivAt_const s v)
    rw [map_zero,add_zero] at e1'
    have e1 : HasDerivAt (fun s : ℝ => Φ (NormedSpace.exp (s • A) v)) (Φ ((NormedSpace.exp (s • A)*A) v)) s :=
      Φ.hasFDerivAt.comp_hasDerivAt s e1'
    have e2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • B)) (-(B*NormedSpace.exp ((-s) • B))) s := by
      have := (hasDerivAt_exp_smul_const' B (-s)).scomp s (hasDerivAt_neg s)
      convert this using 1; simp
    have e3 := e2.clm_apply e1
    convert e3 using 1
    have c : Commute A (NormedSpace.exp (s • A)) := ((Commute.refl A).smul_right s).exp_right
    have c2 : Commute B (NormedSpace.exp ((-s) • B)) := ((Commute.refl B).smul_right (-s)).exp_right
    have k1 : (NormedSpace.exp (s • A)*A) v=A (NormedSpace.exp (s • A) v) := by
      rw [← c.eq]; rfl
    have k2 : ∀ w,NormedSpace.exp ((-s) • B) (B w)=B (NormedSpace.exp ((-s) • B) w) := fun w => by
      change (NormedSpace.exp ((-s) • B)*B) w=(B*NormedSpace.exp ((-s) • B)) w
      rw [c2.eq]
    rw [k1,h,k2,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply]
    abel
  have hc : g t=g 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [g,neg_zero,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply] at hc
  have key : ∀ w,NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) w)=w := fun w => by
    show (NormedSpace.exp (t • B)*NormedSpace.exp ((-t) • B)) w=w
    rw [← exp_smul_add,add_neg_cancel,zero_smul,NormedSpace.exp_zero]; rfl
  have e := congrArg (fun w => NormedSpace.exp (t • B) w) hc
  simp only at e
  rw [key] at e
  exact e

end inter

section ibp
open Set

theorem int_decay16 {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T,(1+t)^(-((1:ℝ)/6))=6/5*((1+T)^((5:ℝ)/6)-1) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((1:ℝ)/6))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,?_⟩)]
  · norm_num; ring_nf
  · intro h
    rcases Set.mem_uIcc.1 h with h|h <;> linarith [h.1,h.2]

/-- **A slowly varying weight against an integrand with an integrated tail bound**:
if `φ(0)=0`, `|φ'|≤λ` and `|∫_a^TP|≤K(1+a)^{-1/6}`, then `|∫_0^TφP|≤(6/5)λK(1+T)^{5/6}`
(integration by parts against `∫_t^TP`). -/
theorem ibp_tail {P φ φ' : ℝ → ℝ} {T K l : ℝ} (hT : 0 ≤ T) (hl : 0 ≤ l) (hK : 0 ≤ K)
    (hP : Continuous P) (hφ : ∀ x,HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') (h0 : φ 0=0)
    (hb : ∀ x ∈ Icc 0 T,|φ' x| ≤ l) (tail : ∀ a ∈ Icc 0 T,|∫ t in a..T,P t| ≤ K*(1+a)^(-((1:ℝ)/6))) :
    |∫ t in (0:ℝ)..T,φ t*P t| ≤ 6/5*(l*K)*(1+T)^((5:ℝ)/6) := by
  let v : ℝ → ℝ := fun t => ∫ x in T..t,P x
  have hv : ∀ x,HasDerivAt v (P x) x := fun x => (hP.integral_hasStrictDerivAt T x).hasDerivAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=0) (b:=T)
    hφc.continuousOn hvc.continuousOn (fun x _ => hφ x) (fun x _ => hv x)
    (hφ'.intervalIntegrable _ _) (hP.intervalIntegrable _ _)
  have vT : v T=0 := intervalIntegral.integral_same
  rw [vT,h0,mul_zero,zero_mul,sub_zero,zero_sub] at e
  rw [e,abs_neg]
  have bnd : ∀ x ∈ Icc 0 T,|φ' x*v x| ≤ l*K*(1+x)^(-((1:ℝ)/6)) := by
    intro x hx
    have h1 : |v x| ≤ K*(1+x)^(-((1:ℝ)/6)) := by
      have : v x=-∫ t in x..T,P t := intervalIntegral.integral_symm _ _
      rw [this,abs_neg]; exact tail x hx
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hb x hx) h1 (abs_nonneg _) hl
  calc |∫ x in (0:ℝ)..T,φ' x*v x| ≤ ∫ x in (0:ℝ)..T,|φ' x*v x| :=
        intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ x in (0:ℝ)..T,l*K*(1+x)^(-((1:ℝ)/6)) := by
        refine intervalIntegral.integral_mono_on hT ?_ ?_ bnd
        · exact ((hφ'.mul hvc).abs).intervalIntegrable _ _
        · refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
            fun x hx => Or.inl ?_)
          rcases Set.mem_uIcc.1 hx with h|h <;> (show (1:ℝ)+x ≠ 0; linarith [h.1,h.2])
    _ = l*K*(6/5*((1+T)^((5:ℝ)/6)-1)) := by rw [intervalIntegral.integral_const_mul,int_decay16 hT]
    _ ≤ 6/5*(l*K)*(1+T)^((5:ℝ)/6) := by nlinarith [mul_nonneg hl hK]

end ibp

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T₄" => FourSlots J → ℝ

/-- Flattening the four slots. -/
def flat : (Fin 4 → J) ≃ FourSlots J where
  toFun t := ((t 0,t 1),(t 2,t 3))
  invFun s := ![s.1.1,s.1.2,s.2.1,s.2.2]
  left_inv t := by funext k; fin_cases k <;> rfl
  right_inv s := rfl

/-- A four-leg tensor as a four-slot function. -/
def toF : Ten J 4 →L[ℝ] (T₄) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K s => K.ofLp (flat.symm s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem toF_apply (K : Ten J 4) (s : FourSlots J) : toF K s=K.ofLp (flat.symm s) := rfl

/-- **`𝖢_4` is the four-leg harmonic generator.** -/
theorem toF_cSum (U : Matrix I I ℝ) (K : Ten J 4) :
    toF (cSum (j:=4) (energyDriftMatrix U)ᵀ K)=fourthHarmonicOperator U (toF K) := by
  funext s
  rcases s with ⟨⟨a,b⟩,c,d⟩
  rw [fourth_harmonic_operator_apply]
  simp only [toF_apply,cSum,Fin.sum_univ_four,fourthHarmonicGenerator,firstCoefficientLeg,
    rotatedCoefficientLeg,mulVec,dotProduct,transpose_apply,fourRot2,fourRot3,rotateFour,
    Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Function.comp_apply,flat]
  simp only [ContinuousLinearMap.add_apply,WithLp.ofLp_add,Pi.add_apply,legOp_apply,transpose_apply]
  congr 1; congr 1; congr 1
  all_goals
    refine Finset.sum_congr rfl fun x _ => congrArg₂ (·*·) (by simp) (congrArg K.ofLp ?_)
    funext k; fin_cases k <;> rfl

/-- **The level exponential is the damped four-leg flow.** -/
theorem toF_exp (U : Matrix I I ℝ) (τ nn s : ℝ) (K : Ten J 4) :
    toF (NormedSpace.exp (τ • (nn • cSum (j:=4) (energyDriftMatrix U)ᵀ-s • 1)) K)=
      Real.exp (-(s*τ)) • fourthHarmonicFlow U (τ*nn) (toF K) := by
  have e1 : τ • (nn • cSum (j:=4) (energyDriftMatrix U)ᵀ-s • 1)=
      (τ*nn) • cSum (j:=4) (energyDriftMatrix U)ᵀ+algebraMap ℝ (Ten J 4 →L[ℝ] Ten J 4) (-(s*τ)) := by
    rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,neg_smul,mul_comm s τ]
  rw [e1,exp_shift,ContinuousLinearMap.smul_apply,map_smul,
    exp_inter toF _ (fourthHarmonicOperator U) (toF_cSum U)]
  rfl

/-- The four-slot pairing against a fixed tensor, as a continuous functional. -/
def pairL (G : T₄) : (T₄) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => fourthTensorPair G F
      map_add' := fun F K => by simp only [fourthTensorPair,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := fun c F => by
        simp only [fourthTensorPair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }

/-- **The level-`(0,0)` tensor read through a four-slot tensor `G`**:
`⟨G,Z(r)⟩=∫_0^rχ(u)e^{-s(r-u)}⟨G,e^{(r-u)nL^{(4)}}S⟩\,du` for `Z=∫_0^re^{(r-u)(n𝖢_4-s)}χ(u)S\,du`. -/
theorem pair_level0 (U : Matrix I I ℝ) (nn s : ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S : Ten J 4)
    (G : T₄) (r : ℝ) :
    fourthTensorPair G (toF (duh (nn • cSum (j:=4) (energyDriftMatrix U)ᵀ-s • 1) (fun u => χ u • S) r))=
      ∫ u in (0:ℝ)..r,χ u*(Real.exp (-(s*(r-u)))*
        fourthTensorPair G (fourthHarmonicFlow U ((r-u)*nn) (toF S))) := by
  set A := nn • cSum (j:=4) (energyDriftMatrix U)ᵀ-s • 1
  have hf : Continuous fun u : ℝ => χ u • S := hχ.smul continuous_const
  have d := duh_split A hf r r
  rw [sub_self,duh_zero,map_zero,zero_add] at d
  have ci : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • A) (χ u • S) :=
    ((exp_cont A).comp (continuous_const.sub continuous_id)).clm_apply hf
  have ci2 : Continuous fun u : ℝ => toF (NormedSpace.exp ((r-u) • A) (χ u • S)) := toF.continuous.comp ci
  rw [d]
  change pairL G (toF _)=_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (ci.intervalIntegrable _ _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (ci2.intervalIntegrable 0 r)]
  refine integral_congr fun u _ => ?_
  simp only [map_smul,smul_eq_mul]
  rw [show toF (NormedSpace.exp ((r-u) • A) S)=_ from toF_exp U (r-u) nn s S,map_smul,smul_eq_mul]
  rfl


/-! ### `𝖱_2` in slot form -/

/-- A quadratic coefficient as a slot array. -/
def matSlot (X : Matrix J J ℝ) : SlotArray J 2 := fun t => X (t 0) (t 1)

omit [NeZero M] in
theorem matSlot_symm {X : Matrix J J ℝ} (hX : ∀ a b,X a b=X b a) : SlotSymmetric (matSlot X) := by
  intro p t
  have h01 : p 0 ≠ p 1 := fun e => absurd (p.injective e) (by decide)
  simp only [matSlot,slotPerm,Equiv.coe_fn_mk,Function.comp_apply]
  have e0 : p 0=0 ∨ p 0=1 := by omega
  have e1 : p 1=0 ∨ p 1=1 := by omega
  rcases e0 with h0|h0 <;> rcases e1 with h1|h1
  · exact (h01 (h0.trans h1.symm)).elim
  · rw [h0,h1]
  · rw [h0,h1]; exact hX _ _
  · exact (h01 (h0.trans h1.symm)).elim

omit [NeZero M] in
/-- The rotations of the four slots are slot permutations. -/
theorem rot_slot {Z : SlotArray J 4} (hZ : SlotSymmetric Z) (s : FourSlots J) :
    Z (flat.symm (rotateFour.symm s))=Z (flat.symm s) := by
  have := hZ (finRotate 4).symm (flat.symm s)
  rw [← this]
  congr 1
  funext k; fin_cases k <;> rfl

/-- **`𝖱_2` read through a symmetric four-tensor is the slot rise**:
`⟨slotRaise_A(X),Z⟩=∑_s𝖱_2X(s)Z(s)` for symmetric `X` and `Z`. -/
theorem raise_pair (A : Matrix I I ℝ) {X : Matrix J J ℝ} (hX : ∀ a b,X a b=X b a)
    {Z : SlotArray J 4} (hZ : SlotSymmetric Z) :
    slotPair (slotRaise A (matSlot X)) Z=∑ s,energyR2 A X s*Z (flat.symm s) := by
  have hh := matSlot_symm hX
  have l1 : slotPair (slotRaise A (matSlot X)) Z=-2*slotPair (slotInsert A (matSlot X)) Z := by
    have : slotPair (slotRaise A (matSlot X)) Z=(-2)*slotPair (slotSym (slotInsert A (slotSym (matSlot X)))) Z := by
      simp only [slotPair,slotRaise,Finset.mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      push_cast; ring
    rw [this,slot_pair_sym _ hZ,slot_sym_fixed hh]
  have cub (t : Fin 4 → J) : cubicTensorSlot A X (flat t)=slotInsert A (matSlot X) t := by
    simp only [cubicTensorSlot,slotInsert,slotCubic,flat,Equiv.coe_fn_mk,matSlot,slotTail,slotCons]
    refine sum_congr rfl fun i _ => ?_
    rw [hX]; rfl
  have rot (k : FourSlots J → FourSlots J) (hk : ∀ s,Z (flat.symm s)=Z (flat.symm (k s)))
      (e : FourSlots J ≃ FourSlots J) (he : ∀ s,e.symm s=k s) :
      (∑ s,cubicTensorSlot A X (e s)*Z (flat.symm s))=∑ s,cubicTensorSlot A X s*Z (flat.symm s) := by
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun s _ => ?_
    rw [Equiv.apply_symm_apply,he,← hk]
  have k1 : ∀ s,Z (flat.symm s)=Z (flat.symm (rotateFour.symm s)) := fun s => (rot_slot hZ s).symm
  have k2 : ∀ s,Z (flat.symm s)=Z (flat.symm (rotateFour.symm (rotateFour.symm s))) := fun s => by
    rw [rot_slot hZ,rot_slot hZ]
  have k3 : ∀ s,Z (flat.symm s)=Z (flat.symm (rotateFour.symm (rotateFour.symm (rotateFour.symm s)))) :=
    fun s => by rw [rot_slot hZ,rot_slot hZ,rot_slot hZ]
  have r1 := rot _ k1 rotateFour (fun s => rfl)
  have r2 := rot _ k2 (rotateFour.trans rotateFour) (fun s => rfl)
  have r3 := rot _ k3 ((rotateFour.trans rotateFour).trans rotateFour) (fun s => rfl)
  simp only [Equiv.trans_apply] at r2 r3
  have e0 : (∑ s,cubicTensorSlot A X s*Z (flat.symm s))=slotPair (slotInsert A (matSlot X)) Z := by
    rw [← flat.sum_comp]; simp only [Equiv.symm_apply_apply,cub]; rfl
  simp only [energyR2,add_mul,mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib,r1,r2,r3,e0]
  rw [l1]; ring

section level0
open Set
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

/-- The `D_n` integrand `P(t)=⟨𝖱_2X,e^{tL^{(4)}}𝖱_2C⟩`. -/
def dnP (X C : Matrix J J ℝ) (t : ℝ) : ℝ :=
  fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ C))

theorem dnP_cont (X C : Matrix J J ℝ) : Continuous (dnP hε hs X C) := by
  have hf : Continuous fun t => fourthHarmonicFlow U t (energyR2 U⁻¹ C) :=
    continuous_iff_continuousAt.mpr (fun t => (fourth_harmonic_flow_derivative U _ t).continuousAt)
  exact (pairL (energyR2 U⁻¹ X)).continuous.comp hf

/-- **Level `(0,0)` against `D_n` at one slab.** With `toF S=𝖱_2C` and the time window `[0,nr]`,
`|⟨𝖱_2X,Z(r)⟩-χ(r)n^{-1}⟨X,D_nC⟩|≤n^{-1}[(6/5)((L_1+sL_0)/n)K(1+nr)^{5/6}+L_0K(1+n\min(r,1))^{-1/6}]`,
where `K` is the tail constant `|∫_a^bP|≤K(1+a)^{-1/6}` of le:return-tail (`slab_return_tail`). -/
theorem level0_dn (hn : 0<n) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    {L0 L1 sd K B r : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sd) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    (X C : Matrix J J ℝ) (hX : ∀ a b,X a b=X b a) (S : Ten J 4) (hS : toF S=energyR2 U⁻¹ C)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs X C t| ≤ K*(1+a)^(-((1:ℝ)/6))) :
    |fourthTensorPair (energyR2 U⁻¹ X)
        (toF (duh ((n:ℝ) • cSum (j:=4) (energyDriftMatrix U)ᵀ-sd • 1) (fun u => χ u • S) r))-
      χ r/n*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C)| ≤
      (6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun x => (hχ x).continuousAt
  set P := dnP hε hs X C
  have hP : Continuous P := dnP_cont hε hs X C
  -- the pairing as a time integral
  have e1 := pair_level0 U n sd hχc S (energyR2 U⁻¹ X) r
  rw [hS] at e1
  set g : ℝ → ℝ := fun t => χ (r-t/n)*Real.exp (-(sd*(t/n)))
  have e2 : (∫ u in (0:ℝ)..r,χ u*(Real.exp (-(sd*(r-u)))*
      fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U ((r-u)*n) (energyR2 U⁻¹ C))))=
      (∫ t in (0:ℝ)..n*r,g t*P t)/n := by
    have := intervalIntegral.integral_comp_sub_div (a:=0) (b:=n*r)
      (fun u => χ u*(Real.exp (-(sd*(r-u)))*
        fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U ((r-u)*n) (energyR2 U⁻¹ C)))) hn'.ne' r
    rw [show r-n*r/n=0 by field_simp; ring,show r-0/(n:ℝ)=r by simp,smul_eq_mul] at this
    rw [eq_div_iff hn'.ne',mul_comm,← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [g,P,dnP]
    rw [show (r-(r-t/n))*n=t by field_simp; ring,show r-(r-t/(n:ℝ))=t/n by ring]; ring
  have e3 : quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C)=∫ t in (0:ℝ)..n,P t :=
    physical_fourth_return_pairing one_pos zero_le_one hε hs X C hX
  rw [e1,e2,e3]
  -- split
  have hint (a b : ℝ) : IntervalIntegrable P MeasureTheory.volume a b := hP.intervalIntegrable a b
  have split : (∫ t in (0:ℝ)..n*r,g t*P t)/n-χ r/n*∫ t in (0:ℝ)..n,P t=
      ((∫ t in (0:ℝ)..n*r,(g t-χ r)*P t)+χ r*∫ t in (n:ℝ)..n*r,P t)/n := by
    have hg : Continuous g := (hχc.comp (continuous_const.sub (continuous_id.div_const _))).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg))
    have a1 : (∫ t in (0:ℝ)..n*r,(g t-χ r)*P t)=(∫ t in (0:ℝ)..n*r,g t*P t)-χ r*∫ t in (0:ℝ)..n*r,P t := by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (f:=fun t => g t*P t) (g:=fun t => χ r*P t)
        ((hg.mul hP).intervalIntegrable _ _)
        ((continuous_const.mul hP).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    have a2 : (∫ t in (n:ℝ)..n*r,P t)=(∫ t in (0:ℝ)..n*r,P t)-∫ t in (0:ℝ)..n,P t := by
      rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
    rw [a1,a2]; field_simp; ring
  rw [split,abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the slowly varying weight
    have hφ : ∀ x,HasDerivAt (fun t => g t-χ r)
        (-(χ' (r-x/n)*(1/n))*Real.exp (-(sd*(x/n)))+χ (r-x/n)*(Real.exp (-(sd*(x/n)))*(-(sd*(1/n))))) x := by
      intro x
      have d1 : HasDerivAt (fun t : ℝ => r-t/n) (-(1/n)) x := by
        simpa using (hasDerivAt_const x r).sub ((hasDerivAt_id x).div_const (n:ℝ))
      have d2 : HasDerivAt (fun t : ℝ => -(sd*(t/n))) (-(sd*(1/n))) x := by
        simpa using (((hasDerivAt_id x).div_const (n:ℝ)).const_mul sd).neg
      have := ((hχ (r-x/n)).comp x d1).mul (d2.exp)
      simpa [g,neg_mul,mul_neg] using this.sub_const (χ r)
    have L00 : 0 ≤ L0 := (abs_nonneg _).trans (hL0 0)
    have L10 : 0 ≤ L1 := (abs_nonneg _).trans (hL1 0)
    refine ibp_tail (mul_nonneg hn'.le hr) (div_nonneg (by positivity) hn'.le) hK hP hφ ?_ (by simp [g]) ?_ ?_
    · exact ((hχ'.comp (continuous_const.sub (continuous_id.div_const _))).mul continuous_const).neg.mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg)) |>.add
        ((hχc.comp (continuous_const.sub (continuous_id.div_const _))).mul
          ((Real.continuous_exp.comp ((continuous_const.mul (continuous_id.div_const _)).neg)).mul continuous_const))
    · intro x hx
      have ex : Real.exp (-(sd*(x/n))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ sd*(x/n) := mul_nonneg hsd (div_nonneg hx.1 hn'.le); linarith)
      have ex0 : 0 ≤ Real.exp (-(sd*(x/n))) := (Real.exp_pos _).le
      have h1 := hL1 (r-x/n)
      have h0 := hL0 (r-x/n)
      rw [show (L1+sd*L0)/n=L1*(1/n)+L0*(sd*(1/n)) by ring]
      have hn1 : 0 ≤ 1/(n:ℝ) := by positivity
      calc _ ≤ |χ' (r-x/n)*(1/n)*Real.exp (-(sd*(x/n)))|+|χ (r-x/n)*(Real.exp (-(sd*(x/n)))*(sd*(1/n)))| := by
            rw [show -(χ' (r-x/n)*(1/n))*Real.exp (-(sd*(x/n)))+χ (r-x/n)*(Real.exp (-(sd*(x/n)))*(-(sd*(1/n))))=
              -(χ' (r-x/n)*(1/n)*Real.exp (-(sd*(x/n))))-χ (r-x/n)*(Real.exp (-(sd*(x/n)))*(sd*(1/n))) by ring]
            refine (abs_sub _ _).trans ?_
            rw [abs_neg]
        _ ≤ L1*(1/n)+L0*(sd*(1/n)) := by
            rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hn1,abs_of_nonneg ex0,
              abs_of_nonneg (mul_nonneg hsd hn1)]
            have k1 : |χ' (r-x/n)| *(1/n)*Real.exp (-(sd*(x/n))) ≤ L1*(1/n) := by
              calc _ ≤ |χ' (r-x/n)| *(1/n)*1 := mul_le_mul_of_nonneg_left ex (by positivity)
                _ ≤ L1*(1/n) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h1 hn1
            have k2 : |χ (r-x/n)| *(Real.exp (-(sd*(x/n)))*(sd*(1/n))) ≤ L0*(sd*(1/n)) := by
              calc _ ≤ |χ (r-x/n)| *(1*(sd*(1/n))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ex (mul_nonneg hsd hn1)) (abs_nonneg _)
                _ ≤ L0*(sd*(1/n)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h0 (mul_nonneg hsd hn1)
            linarith
    · intro a ha
      exact tail a (n*r) ha.1 ha.2 (by nlinarith)
  · -- the window `[0,nr]` against `[0,n]`
    have L00 : 0 ≤ L0 := (abs_nonneg _).trans (hL0 0)
    rw [abs_mul,mul_assoc]
    refine mul_le_mul (hL0 r) ?_ (abs_nonneg _) L00
    rcases le_total r 1 with h|h
    · rw [min_eq_left h,intervalIntegral.integral_symm,abs_neg]
      exact tail (n*r) n (by positivity) (by nlinarith) (by nlinarith)
    · rw [min_eq_right h,mul_one]
      exact tail n (n*r) (by positivity) (by nlinarith) (by nlinarith)

end level0

/-! ### The true Gibbs pairing at the lowest level -/

section gibbs
open scoped InnerProductSpace
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he

/-- The Gram operator moves a real reading by at most `εr`. -/
theorem gram_near_pair {k : ℕ} {W : Matrix I I ℝ} {r : ℝ}
    {O' : symmetricTensors J (k+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W ν g ε r O' E Q) (h : (Fin (k+1) → J) → ℝ)
    (K : symmetricTensors J (k+1)) :
    |∑ t,h t*((E K).val t).re-∑ t,h t*(K.val t).re| ≤ Real.sqrt (∑ t,h t^2)*(ε*r*cLength K.val) := by
  rw [← sum_sub_distrib]
  have eq : ∀ t,h t*((E K).val t).re-h t*(K.val t).re=h t*(((E K).val-K.val) t).re := by
    intro t; simp [mul_sub]
  simp only [eq]
  exact (EulerSum.re_pair_le h _).trans (mul_le_mul_of_nonneg_left (hD.near K) (Real.sqrt_nonneg _))

include hν hg he in
/-- **The first descent with the true Gram operator**: a quadratic test grade `O_2X` reads the
generator on a quartic grade `O_4b` as `-ε⟨𝖱_2X,b⟩` (four-slot pairing), up to `E_4-1`. -/
theorem descent0 (hn : 0<n) {U A : Matrix I I ℝ} (inv : A*U=1) {r : ℝ}
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U ν g ε r O₄ E₄ Q₄)
    {X : Matrix J J ℝ} (hX : ∀ a b,X a b=X b a) {b : SlotArray J 4} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol 4 p) (e : v hp.temperate=(O U b).val) :
    |⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate ν g ε 0 hp.temperate)⟫_ℝ+
        ε*fourthTensorPair (energyR2 A X) (fun s => b (flat.symm s))| ≤
      ε*(24*(Real.sqrt (∑ t,slotRaise A (matSlot X) t^2)*(ε*r*cLength (symC b hb).val))) := by
  have d := real_descent_pair (i:=0) hν hg he hn inv hD (matSlot X) hb hp e
  rw [d]
  have f24 : ((2*(0+1)+2).factorial:ℝ)=24 := by norm_num [Nat.factorial]
  rw [f24]
  have rp := raise_pair A hX hb
  have re : ∀ t,((symC b hb).val t).re=b t := fun t => by simp [symC,cSlots]
  have gn := gram_near_pair hD (slotRaise A (matSlot X)) (symC b hb)
  simp only [re] at gn
  have ep : fourthTensorPair (energyR2 A X) (fun s => b (flat.symm s))=24*slotPair (slotRaise A (matSlot X)) b := by
    rw [rp]; simp only [fourthTensorPair]; norm_num [Nat.factorial]
  rw [ep]
  unfold slotPair
  rw [show -ε*(24*∑ t,slotRaise A (matSlot X) t*((E₄ (symC b hb)).val t).re)+
      ε*(24*∑ t,slotRaise A (matSlot X) t*b t)=
      -(ε*24*((∑ t,slotRaise A (matSlot X) t*((E₄ (symC b hb)).val t).re)-
        ∑ t,slotRaise A (matSlot X) t*b t)) by ring,abs_neg,abs_mul,abs_mul,abs_of_nonneg he]
  rw [show |(24:ℝ)|=24 by norm_num]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gn (by norm_num)) he

end gibbs

/-! ### The first line at one slab -/

section first
open scoped InnerProductSpace
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- **le:gr-identities, first line, `l=0`, at one slab.** For the level-`(0,0)` tensor
`Z(r)=∫_0^re^{(r-u)(n𝖢_4-s)}χ(u)\,cS\,du` with `S` flattening to `𝖱_2C`, a quadratic test grade
`O_2X` reads the generator on `O_4Z(r)` as `-εcχ(r)n^{-1}⟨X,D_nC⟩`, up to the time shift, the
damping, the window and `E_4-1`. -/
theorem first_line0 (hn : 0<n) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    {L0 L1 sd K B r ρ c : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sd) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U 1 1 ε ρ O₄ E₄ Q₄)
    (X C : Matrix J J ℝ) (hX : ∀ a b,X a b=X b a) (S : Ten J 4) (hS : toF S=energyR2 U⁻¹ C)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs X C t| ≤ K*(1+a)^(-((1:ℝ)/6)))
    (hb : SlotSymmetric (duh ((n:ℝ) • cSum (j:=4) (energyDriftMatrix U)ᵀ-sd • 1) (fun u => χ u • (c • S)) r).ofLp)
    {p : Phase n M → ℝ} (hp : Pol 4 p)
    (e : v hp.temperate=(O U (duh ((n:ℝ) • cSum (j:=4) (energyDriftMatrix U)ᵀ-sd • 1) (fun u => χ u • (c • S)) r).ofLp).val) :
    |⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ+
        ε*c*(χ r/n*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C))| ≤
      ε*|c| *((6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n)+
      ε*(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ*cLength (symC _ hb).val))) := by
  have inv : U⁻¹*U=1 := (physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).1
  have d := descent0 one_pos zero_le_one hε hn inv hD hX hb hp e
  set A := (n:ℝ) • cSum (j:=4) (energyDriftMatrix U)ᵀ-sd • 1
  have lin : duh A (fun u => χ u • (c • S)) r=c • duh A (fun u => χ u • S) r := by
    unfold duh
    rw [show (fun u => NormedSpace.exp ((-u) • A) (χ u • (c • S)))=
      fun u => c • NormedSpace.exp ((-u) • A) (χ u • S) from funext fun u => by rw [smul_comm,map_smul],
      intervalIntegral.integral_smul,map_smul]
  have ft : fourthTensorPair (energyR2 U⁻¹ X) (fun s => (duh A (fun u => χ u • (c • S)) r).ofLp (flat.symm s))=
      c*fourthTensorPair (energyR2 U⁻¹ X) (toF (duh A (fun u => χ u • S) r)) := by
    rw [lin]
    simp only [fourthTensorPair,toF_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ft] at d
  have l0 := level0_dn hε hs hn hχ hχ' hL0 hL1 hsd hK hB hr hrB X C hX S hS tail
  set Lv := fourthTensorPair (energyR2 U⁻¹ X) (toF (duh A (fun u => χ u • S) r))
  set Dv := χ r/n*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C)
  set G := ⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ
  have : G+ε*c*Dv=(G+ε*(c*Lv))-ε*c*(Lv-Dv) := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  rw [add_comm (ε*|c| *_)]
  refine add_le_add d ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left l0 (mul_nonneg hε (abs_nonneg _))

end first

end
end SlabHeat3D
