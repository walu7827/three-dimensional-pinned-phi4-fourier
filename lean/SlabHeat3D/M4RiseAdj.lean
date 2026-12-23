import SlabHeat3D.M4RiseSq
import SlabHeat3D.M4RecSlab
import SlabHeat3D.M4Descent
import SlabHeat3D.M4ReadAdjSlab

/-!
# M4: the rise is read back by three position legs (le:gr-coarse)

growing.tex, proof of le:gr-coarse: the rise of the recursion is estimated
by "the time-square estimate of Lemma~\ref{le:threeleg}(ii) for the three new
legs". The `ℓ²` adjoint of the rise `𝖱=-(d+1)Sym∘Ins∘Sym` is
`-(d+1)Sym∘Ret∘Sym`, whose return column is the equal-site position reading
of the first three slots (`return_read_sq`). `rise_adj_le`:
`‖𝖱^*b‖≤(d+1)‖D_{(0,1,2)}Sym b‖`. Symmetrizing permutes the slots, and a
reading of a slot-permuted tensor is a reading on permuted slots
(`read3_permT`); `rise_adj_sq`: `‖𝖱^*b‖²≤(d+1)²/(d+3)!·∑_p‖D_{p^{-1}(0,1,2)}b‖²`.
-/

namespace SlabHeat3D
open Finset Tensor Function
open scoped InnerProductSpace

section reindex
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- The slot-permuted tensor `K(t∘p)`. -/
def permT (p : Equiv.Perm (Fin j)) (K : Ten J j) : Ten J j := WithLp.toLp 2 fun t => K.ofLp (t ∘ p)

theorem permS_inj (p : Equiv.Perm (Fin j)) {s : Fin 3 → Fin j} (hs : Injective s) :
    Injective (p.symm ∘ s) := p.symm.injective.comp hs

/-- `Rest(p^{-1}∘s)≃Rest s`, `r↦p r`. -/
def restSlotPerm (p : Equiv.Perm (Fin j)) (s : Fin 3 → Fin j) : Rest (p.symm ∘ s) ≃ Rest s where
  toFun r := ⟨p r.1,fun ⟨k,hk⟩ => r.2 ⟨k,by simp [hk]⟩⟩
  invFun r := ⟨p.symm r.1,fun ⟨k,hk⟩ => r.2 ⟨k,by simpa using congrArg p hk⟩⟩
  left_inv r := by ext; simp
  right_inv r := by ext; simp

theorem split_perm (p : Equiv.Perm (Fin j)) {s : Fin 3 → Fin j} (hs : Injective s)
    (y : Fin 3 → J) (ρ : Rest s → J) :
    (splitE s hs).symm (y,ρ) ∘ p=(splitE (p.symm ∘ s) (permS_inj p hs)).symm (y,ρ ∘ restSlotPerm p s) := by
  funext r
  by_cases h : r ∈ Set.range (p.symm ∘ s)
  · obtain ⟨k,rfl⟩ := h
    rw [splitE_symm_slot (p.symm ∘ s) (permS_inj p hs) y _ k]
    simp only [comp_apply,Equiv.apply_symm_apply]
    exact splitE_symm_slot s hs y ρ k
  · have h' : p r ∉ Set.range s := fun ⟨k,hk⟩ => h ⟨k,by simp [hk]⟩
    rw [show r=(⟨r,h⟩ : Rest (p.symm ∘ s)).1 from rfl,
      splitE_symm_rest (p.symm ∘ s) (permS_inj p hs) y _ ⟨r,h⟩]
    simp only [comp_apply]
    exact splitE_symm_rest s hs y ρ ⟨p r,h'⟩

/-- **A reading of a slot-permuted tensor is a reading on the permuted slots.** -/
theorem read3_permT {ι : Type*} [Fintype ι] (p : Equiv.Perm (Fin j)) {s : Fin 3 → Fin j} (hs : Injective s)
    (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c (permT p K) q^2=
      ∑ q : ι × (Rest (p.symm ∘ s) → J),read3 (p.symm ∘ s) (permS_inj p hs) c K q^2 := by
  have e : ∀ q : ι × (Rest s → J),read3 s hs c (permT p K) q=
      read3 (p.symm ∘ s) (permS_inj p hs) c K (q.1,q.2 ∘ restSlotPerm p s) := by
    intro q
    simp only [read3,permT]
    refine sum_congr rfl fun y _ => ?_
    rw [← split_perm p hs y q.2]
  simp only [e]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  exact ((restSlotPerm p s).symm.arrowCongr (Equiv.refl J)).sum_comp
    (fun ρ => read3 (p.symm ∘ s) (permS_inj p hs) c K (i,ρ)^2)

end reindex


section rise
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

omit [DecidableEq I] in
theorem pair_sym_sym {d : ℕ} (X b : SlotArray J d) : slotPair (slotSym X) b=slotPair X (slotSym b) := by
  rw [slot_pair_comm,← slot_pair_sym b (slot_sym_symmetric X),slot_pair_comm,
    slot_pair_sym X (slot_sym_symmetric b)]

omit [DecidableEq I] in
theorem norm_sym_le {d : ℕ} (a : SlotArray J d) :
    ‖(WithLp.toLp 2 (slotSym a) : Ten J d)‖ ≤ ‖(WithLp.toLp 2 a : Ten J d)‖ := by
  have h := slot_sym_contract a
  simp only [slotSq] at h
  have : ‖(WithLp.toLp 2 (slotSym a) : Ten J d)‖^2 ≤ ‖(WithLp.toLp 2 a : Ten J d)‖^2 := by
    rw [norm_toLp_sq,norm_toLp_sq]; exact h
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2

/-- **`‖𝖱^*b‖≤(d+1)‖D_{(0,1,2)}Sym b‖`**, the equal-site position reading. -/
theorem rise_adj_le (A : Matrix I I ℝ) (d : ℕ) (b : Ten J (d+3)) :
    ‖ContinuousLinearMap.adjoint (riseL A d) b‖ ≤ ((d:ℝ)+1)*
      ‖readL (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow A i)
        (WithLp.toLp 2 (slotSym b.ofLp) : Ten J (d+3))‖ := by
  set x := ContinuousLinearMap.adjoint (riseL A d) b
  set Rd := ‖readL (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow A i)
        (WithLp.toLp 2 (slotSym b.ofLp) : Ten J (d+3))‖
  have h1 : ‖x‖^2=⟪riseL A d x,b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact ContinuousLinearMap.adjoint_inner_right _ x b
  have h2 : ⟪riseL A d x,b⟫_ℝ=slotPair (slotRaise A x.ofLp) b.ofLp := by
    have e : riseL A d x=WithLp.toLp 2 (slotRaise A x.ofLp) := rfl
    rw [e,show b=WithLp.toLp 2 b.ofLp from rfl,inner_toLp]; rfl
  have h3 : slotPair (slotRaise A x.ofLp) b.ofLp=
      -((d:ℝ)+1)*slotPair (slotSym x.ofLp) (slotReturnColumn A (slotSym b.ofLp)) := by
    have : slotPair (slotRaise A x.ofLp) b.ofLp=
        -((d:ℝ)+1)*slotPair (slotSym (slotInsert A (slotSym x.ofLp))) b.ofLp := by
      simp only [slotPair,slotRaise,mul_sum,mul_assoc]
    rw [this,pair_sym_sym,slot_insert_adjoint]
  have h4 : |slotPair (slotSym x.ofLp) (slotReturnColumn A (slotSym b.ofLp))| ≤
      ‖(WithLp.toLp 2 (slotSym x.ofLp) : Ten J (d+1))‖*
        ‖(WithLp.toLp 2 (slotReturnColumn A (slotSym b.ofLp)) : Ten J (d+1))‖ := by
    rw [slotPair,← inner_toLp]; exact abs_real_inner_le_norm _ _
  have h5 : ‖(WithLp.toLp 2 (slotSym x.ofLp) : Ten J (d+1))‖ ≤ ‖x‖ := norm_sym_le x.ofLp
  have h6 : ‖(WithLp.toLp 2 (slotReturnColumn A (slotSym b.ofLp)) : Ten J (d+1))‖=Rd := by
    have : ‖(WithLp.toLp 2 (slotReturnColumn A (slotSym b.ofLp)) : Ten J (d+1))‖^2=Rd^2 := by
      rw [norm_toLp_sq,return_read_sq,norm_readL_sq]
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (slotReturnColumn A (slotSym b.ofLp)) : Ten J (d+1))),this,
      Real.sqrt_sq (norm_nonneg _)]
  have hd : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  have key : ‖x‖^2 ≤ ((d:ℝ)+1)*Rd*‖x‖ := by
    rw [h1,h2,h3]
    have := abs_le.1 (h4.trans (mul_le_mul h5 h6.le (norm_nonneg _) (norm_nonneg _)))
    nlinarith [this.1,this.2]
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg hd (norm_nonneg _)
  · nlinarith


omit [DecidableEq I] in
theorem sym_eq_avg {d : ℕ} (b : Ten J d) :
    (WithLp.toLp 2 (slotSym b.ofLp) : Ten J d)=((d.factorial:ℝ)⁻¹) • ∑ p : Equiv.Perm (Fin d),permT p b := by
  ext t
  simp [slotSym,permT,slotPerm,div_eq_inv_mul]

/-- **`‖𝖱^*b‖²≤(d+1)²/(d+3)!·∑_p‖D_{p^{-1}(0,1,2)}b‖²`.** -/
theorem rise_adj_sq (A : Matrix I I ℝ) (d : ℕ) (b : Ten J (d+3)) :
    ‖ContinuousLinearMap.adjoint (riseL A d) b‖^2 ≤ ((d:ℝ)+1)^2/((d+3).factorial:ℝ)*
      ∑ p : Equiv.Perm (Fin (d+3)),‖readL (p.symm ∘ firstThree d) (permS_inj p (firstThree_inj d))
        (fun _ i => energyPositionRow A i) b‖^2 := by
  set c : Fin 3 → I → J → ℝ := fun _ i => energyPositionRow A i
  set R := readL (firstThree d) (firstThree_inj d) c
  set N : ℝ := ((d+3).factorial:ℝ)
  have hN : 0<N := by positivity
  have h1 := rise_adj_le A d b
  rw [sym_eq_avg,map_smul,map_sum] at h1
  have h2 : ‖((d+3).factorial:ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin (d+3)),R (permT p b)‖ ≤
      N⁻¹*∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hN)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hN.le)
  have h3 : (∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖)^2 ≤
      N*∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖^2 := by
    have := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Equiv.Perm (Fin (d+3)))))
      (f:=fun p => ‖R (permT p b)‖)
    simpa [N,Fintype.card_perm] using this
  have h4 : ∀ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖^2=
      ‖readL (p.symm ∘ firstThree d) (permS_inj p (firstThree_inj d)) c b‖^2 := by
    intro p; rw [norm_readL_sq,norm_readL_sq,read3_permT]
  simp only [h4] at h3
  set S := ∑ p : Equiv.Perm (Fin (d+3)),‖readL (p.symm ∘ firstThree d) (permS_inj p (firstThree_inj d)) c b‖^2
  have hd : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  have h5 : ‖ContinuousLinearMap.adjoint (riseL A d) b‖ ≤
      ((d:ℝ)+1)*(N⁻¹*∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hd)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h7 : (((d:ℝ)+1)*(N⁻¹*∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖))^2 ≤ ((d:ℝ)+1)^2/N*S := by
    rw [mul_pow,mul_pow,div_eq_mul_inv]
    have : N⁻¹^2*(∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖)^2 ≤ N⁻¹*S := by
      have e : N⁻¹^2*(N*S)=N⁻¹*S := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc ((d:ℝ)+1)^2*(N⁻¹^2*(∑ p : Equiv.Perm (Fin (d+3)),‖R (permT p b)‖)^2)
        ≤ ((d:ℝ)+1)^2*(N⁻¹*S) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  exact h6.trans h7

end rise


section level
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} {I : Type*} [Fintype I]

theorem exp_scalar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (c : ℝ) :
    NormedSpace.exp (c • (1 : V →L[ℝ] V))=Real.exp c • (1 : V →L[ℝ] V) := by
  rw [Real.exp_eq_exp_ℝ,← Algebra.algebraMap_eq_smul_one,← Algebra.algebraMap_eq_smul_one,
    NormedSpace.algebraMap_exp_comm]

theorem exp_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (B : V →L[ℝ] V) (c : ℝ) :
    NormedSpace.exp (B+algebraMap ℝ (V →L[ℝ] V) c)=Real.exp c • NormedSpace.exp B := by
  have c1 : Commute B (algebraMap ℝ (V →L[ℝ] V) c) := Algebra.commute_algebraMap_right _ _
  have rad := NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)
  rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1 (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))
    (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)),← NormedSpace.algebraMap_exp_comm,
    ← Algebra.commutes,← Algebra.smul_def,← Real.exp_eq_exp_ℝ]

theorem adj_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (c : ℝ) (T : V →L[ℝ] V) : ContinuousLinearMap.adjoint (c • T)=c • ContinuousLinearMap.adjoint T := by
  have := (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=V) (F:=V)).map_smulₛₗ c T
  rw [this]; rfl

/-- **The adjoint propagation of a level**:
`(e^{t(n𝖢_j-s)})^*=e^{-st}e^{tn𝖢_j^*}`, in the form `tOpLS` without pairs. -/
theorem adj_exp_level (a : I → J → ℝ) (A : Matrix J J ℝ) (ε nn s t : ℝ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp (t • (nn • cSum (j:=j) A-s • 1)))=
      Real.exp (-(s*t)) • NormedSpace.exp ((t*nn) • tOpLS a univ ∅ A ε) := by
  have hX : cSum (j:=j) A=bOpLS a univ ∅ A ε := by simp [bOpLS,cSumL,cSum,pOpS]
  set B : Ten J j →L[ℝ] Ten J j := (t*nn) • cSum (j:=j) A
  have e1 : t • (nn • cSum (j:=j) A-s • 1)=B+algebraMap ℝ (Ten J j →L[ℝ] Ten J j) (-(s*t)) := by
    rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,neg_smul,mul_comm s t]
  rw [e1,exp_shift,adj_smul,show B=(t*nn) • bOpLS a univ ∅ A ε by rw [← hX],← exp_tOpLS a univ A ε (empty_subset _)]

end level


section slab
open Matrix FiniteMin
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i

/-- `4·2Q_r²·13K`, the time-square constant of one three-leg position reading. -/
noncomputable def riseQ (ν C : ℝ) : ℝ := 4*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))

/-- The time-square estimate of one reading along the adjoint level propagation. -/
theorem slab_read_adj_level {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (g : Ten (SlabCoord (Site n M)) j) :
    ∫ t in (0)..h,‖readL sl hsl (fun _ i => energyPositionRow U⁻¹ i)
        (NormedSpace.exp (t • tOpLS aP univ ∅ A ε) g)‖^2 ≤ riseQ ν C*‖g‖^2 := by
  have e : (fun (_ : Fin 3) (l : Site n M) => energyPositionRow U⁻¹ l)=
      fun k i => offCol U ((fun _ => false) k) ((fun _ l => some l) k) i := by
    funext k i; simp only [offCol,position_site_row]
  rw [e]
  have hb := slab_gr_read_three_adj hν hε hs univ ∅ (empty_subset _) (by simp) sl hsl (subset_univ _)
    (Sum.inl (0,(0,0))) hc hh decay (fun _ => false) (fun _ l => some l) (fun _ => optInj_some) (by simp) g
  refine hb.trans (le_of_eq ?_)
  have h0 : offS (∅ : Finset (Fin j × Fin j)) sl=∅ := by simp [offS]
  simp only [h0,card_empty,sdiff_self,restK,grRate,Nat.cast_zero]
  rw [Real.sq_sqrt (by positivity)]
  simp only [riseQ]; ring_nf; simp

/-- **The time-square estimate of a rise of the recursion on the slab**:
`∫_0^r‖𝖱^*(e^{t(n𝖢-s)})^*x‖²dt≤(d+1)²n^{-1}Q‖x‖²` (le:gr-coarse, the three new legs). -/
theorem slab_rise_read (hn : 0<n) (d : ℕ) {s0 C r : ℝ} (hs0 : 0 ≤ s0) (hc : 0<C) (hr : 0 ≤ r)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : Ten (SlabCoord (Site n M)) (d+3)) :
    ∫ t in (0)..r,‖ContinuousLinearMap.adjoint (riseL U⁻¹ d)
        (ContinuousLinearMap.adjoint (NormedSpace.exp (t • ((n:ℝ) • cSum (j:=d+3) A-s0 • 1))) x)‖^2 ≤
      (((d:ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*‖x‖^2 := by
  set T := tOpLS (j:=d+3) aP univ ∅ A ε
  set N : ℝ := ((d+3).factorial:ℝ)
  have hN : 0<N := by positivity
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  set G : Equiv.Perm (Fin (d+3)) → ℝ → ℝ := fun p τ => ‖readL (p.symm ∘ firstThree d)
    (permS_inj p (firstThree_inj d)) (fun _ i => energyPositionRow U⁻¹ i) (NormedSpace.exp (τ • T) x)‖^2
  have cG : ∀ p,Continuous (G p) := fun p =>
    ((readL _ _ _).continuous.comp ((exp_cont T).clm_apply continuous_const)).norm.pow 2
  have pt : ∀ t ∈ Set.Icc (0:ℝ) r,‖ContinuousLinearMap.adjoint (riseL U⁻¹ d)
      (ContinuousLinearMap.adjoint (NormedSpace.exp (t • ((n:ℝ) • cSum (j:=d+3) A-s0 • 1))) x)‖^2 ≤
      ((d:ℝ)+1)^2/N*∑ p,G p (n*t) := by
    intro t ht
    rw [adj_exp_level aP A ε (n:ℝ) s0 t,ContinuousLinearMap.smul_apply]
    refine (rise_adj_sq _ d _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity))
    have e0 : Real.exp (-(s0*t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have e1 : 0 ≤ Real.exp (-(s0*t)) := (Real.exp_pos _).le
    simp only [G,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg e1,mul_pow,mul_comm t (n:ℝ)]
    have : Real.exp (-(s0*t))^2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) this
  have cF : Continuous fun t : ℝ => ‖ContinuousLinearMap.adjoint (riseL U⁻¹ d)
      (ContinuousLinearMap.adjoint (NormedSpace.exp (t • ((n:ℝ) • cSum (j:=d+3) A-s0 • 1))) x)‖^2 := by
    refine ((ContinuousLinearMap.adjoint (riseL U⁻¹ d)).continuous.comp ?_).norm.pow 2
    exact ((ContinuousLinearMap.adjoint (𝕜:=ℝ)).continuous.comp (exp_cont _)).clm_apply continuous_const
  have cS : Continuous fun t : ℝ => ((d:ℝ)+1)^2/N*∑ p,G p (n*t) :=
    continuous_const.mul (continuous_finset_sum _ fun p _ => (cG p).comp (continuous_mul_left (n:ℝ)))
  have hint : ∀ p,∫ t in (0)..r,G p (n*t)=(n:ℝ)⁻¹*∫ τ in (0)..(n*r),G p τ := by
    intro p
    rw [intervalIntegral.integral_comp_mul_left (G p) hnr.ne',mul_zero,smul_eq_mul]
  calc _ ≤ ∫ t in (0)..r,((d:ℝ)+1)^2/N*∑ p,G p (n*t) :=
        intervalIntegral.integral_mono_on hr (cF.intervalIntegrable _ _) (cS.intervalIntegrable _ _) pt
    _ = ((d:ℝ)+1)^2/N*∑ p,(n:ℝ)⁻¹*∫ τ in (0)..(n*r),G p τ := by
        have ii : ∀ p ∈ (univ : Finset (Equiv.Perm (Fin (d+3)))),
            IntervalIntegrable (fun t => G p (n*t)) MeasureTheory.volume 0 r :=
          fun p _ => ((cG p).comp (continuous_mul_left (n:ℝ))).intervalIntegrable 0 r
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum ii]
        simp only [hint]
    _ ≤ ((d:ℝ)+1)^2/N*∑ _p : Equiv.Perm (Fin (d+3)),(n:ℝ)⁻¹*(riseQ ν C*‖x‖^2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact slab_read_adj_level hν hε hs _ _ hc (by positivity) decay x
    _ = _ := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        rfl

/-- **The rise of the recursion on the slab, time-square form** (le:gr-coarse):
`‖∫_0^re^{(r-u)(n𝖢-s)}𝖱g‖²≤(d+1)²n^{-1}Q∫_0^r‖g‖²`. -/
theorem slab_duh_rise (hn : 0<n) (d : ℕ) {s0 C r : ℝ} (hs0 : 0 ≤ s0) (hc : 0<C) (hr : 0 ≤ r)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {g : ℝ → Ten (SlabCoord (Site n M)) (d+1)} (hg : Continuous g) :
    ‖duh ((n:ℝ) • cSum (j:=d+3) A-s0 • 1) (fun u => riseL U⁻¹ d (g u)) r‖^2 ≤
      (((d:ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*∫ u in (0)..r,‖g u‖^2 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hQ : 0<riseQ ν C := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    have h1 : (1:ℝ) ≤ physRowConst ν := le_max_left _ _
    unfold riseQ; nlinarith [mul_pos (by linarith : (0:ℝ)<physRowConst ν) (by linarith : (0:ℝ)<physRowConst ν)]
  exact duh_rise_sq _ _ hg hr (by positivity) fun x => slab_rise_read hν hε hs hn d hs0 hc hr decay x

/-- **`‖Z_{i+1,0}(r)‖²≤(nε)²(2i+4)²n^{-1}Q∫_0^r‖Z_{i,0}‖²`**: the rise step of
le:gr-coarse for the test tensors without insertions. -/
theorem rec_slab_rise_zero (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (i : ℕ)
    {C r : ℝ} (hs0 : 0 ≤ sc (i+1)) (hc : 0<C) (hr : 0 ≤ r)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*r),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) :
    ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) 0 r‖^2 ≤
      ((n:ℝ)*ε)^2*((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*
        ∫ u in (0)..r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u‖^2 := by
  have e : recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) 0 r=((n:ℝ)*ε) •
      duh ((n:ℝ) • cSum (j:=2*i+3+3) A-sc (i+1) • 1)
        (fun u => riseL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u)) r := by
    rw [← duh_smul]; rfl
  rw [e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (slab_duh_rise hν hε hs hn (2*i+3) hs0 hc hr decay
    (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i 0)) (sq_nonneg _)
end slab

end SlabHeat3D
