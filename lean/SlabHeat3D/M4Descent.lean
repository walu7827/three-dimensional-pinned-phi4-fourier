import SlabHeat3D.M4GradedBound
import SlabHeat3D.M4ReadThree
import SlabHeat3D.SlotContraction
import SlabHeat3D.SlotResidualEstimate

/-!
# M4: the descent of le:gr-weak is a three-leg reading

growing.tex, le:gr-weak: "Here the descent reads three equal-site position
legs of `x_{i+2}`". The return column of `𝖱^*` puts on the momentum slot of
site `i` the contraction of the first three legs with the position row of
`A` at `i`; its squared norm is the squared norm of the three-leg reading
`D_I` with `I=(0,1,2)` and the equal-site position columns.
-/

namespace SlabHeat3D
open Finset Function Tensor
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section general
variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

/-- The first three slots. -/
def firstThree (d : ℕ) : Fin 3 → Fin (d+3) := fun k => ⟨k,by omega⟩

theorem firstThree_inj (d : ℕ) : Injective (firstThree d) := fun a b h => by
  simp only [firstThree,Fin.mk.injEq] at h; exact Fin.ext h

theorem mem_firstThree {r : Fin (d+3)} : r ∈ Set.range (firstThree d) ↔ r.val < 3 := by
  constructor
  · rintro ⟨k,rfl⟩; exact k.2
  · intro h; exact ⟨⟨r.val,h⟩,Fin.ext rfl⟩

/-- The remaining legs of `(0,1,2)` are the last `d`. -/
def restThree (d : ℕ) : Fin d ≃ Rest (firstThree d) where
  toFun k := ⟨⟨k.val+3,by omega⟩,fun h => by have := mem_firstThree.mp h; simp at this⟩
  invFun r := ⟨r.1.val-3,by
    have : ¬ r.1.val < 3 := fun h => r.2 (mem_firstThree.mpr h)
    omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv r := by
    have : ¬ r.1.val < 3 := fun h => r.2 (mem_firstThree.mpr h)
    exact Subtype.ext (Fin.ext (by simp; omega))

theorem cons3_apply (u w z : J) (t : Fin d → J) (k : Fin d) :
    slotCons u (slotCons w (slotCons z t)) ⟨k.val+3,by omega⟩=t k := by
  have e : (⟨k.val+3,by omega⟩ : Fin (d+3))=k.succ.succ.succ := Fin.ext (by simp)
  rw [e]; simp [slotCons]

theorem splitE_three (u w z : J) (t : Fin d → J) :
    (splitE (firstThree d) (firstThree_inj d)).symm
        (slotCons u (slotCons w (slotCons z Fin.elim0)),t ∘ (restThree d).symm)=
      slotCons u (slotCons w (slotCons z t)) := by
  funext r
  by_cases h : r.val < 3
  · obtain ⟨k,hk⟩ := mem_firstThree.mpr h
    subst hk
    rw [splitE_symm_slot]
    fin_cases k <;> rfl
  · have hr : r ∉ Set.range (firstThree d) := fun h' => h (mem_firstThree.mp h')
    rw [splitE_symm_rest (firstThree d) (firstThree_inj d) _ _ ⟨r,hr⟩]
    simp only [comp_apply]
    have e : r=⟨((restThree d).symm ⟨r,hr⟩).val+3,by omega⟩ := Fin.ext (by simp [restThree]; omega)
    conv_rhs => rw [e]
    rw [cons3_apply]

/-- **The return column is the equal-site position reading.** -/
theorem return_read_sq (A : Matrix I I ℝ) (b : SlotArray J (d+3)) :
    ∑ t,slotReturnColumn A b t^2=
      ∑ q : I × (Rest (firstThree d) → J),read3 (firstThree d) (firstThree_inj d)
        (fun _ i => energyPositionRow A i) (WithLp.toLp 2 b : Ten J (d+3)) q^2 := by
  rw [Fintype.sum_prod_type,slot_sum_head]
  simp only [slotReturnColumn,slot_head_cons,slot_tail_cons]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [← ((restThree d).arrowCongr (Equiv.refl J)).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  simp only [read3,slotContract]
  rw [slot_triple_sum (d:=0)]
  simp only [univ_unique,sum_singleton]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  have hy : (Equiv.arrowCongr (restThree d) (Equiv.refl J)) t=t ∘ (restThree d).symm := rfl
  rw [hy]
  have hx : ((default : Fin 0 → J))=Fin.elim0 := Subsingleton.elim _ _
  rw [hx,splitE_three]
  simp only [Fin.prod_univ_three]
  have h0 : slotCons u (slotCons w (slotCons z (Fin.elim0 : Fin 0 → J))) 0=u := rfl
  have h1 : slotCons u (slotCons w (slotCons z (Fin.elim0 : Fin 0 → J))) 1=w := rfl
  have h2 : slotCons u (slotCons w (slotCons z (Fin.elim0 : Fin 0 → J))) 2=z := rfl
  rw [h0,h1,h2]

theorem slotSym_sub (a b : SlotArray J d) : slotSym (a-b)=slotSym a-slotSym b := by
  funext t; simp only [slotSym,Pi.sub_apply,sum_sub_distrib,sub_div]

theorem return_sub (A : Matrix I I ℝ) (b b' : SlotArray J (d+3)) :
    slotReturnColumn A (b-b')=slotReturnColumn A b-slotReturnColumn A b' := by
  funext t
  simp only [slotReturnColumn,Pi.sub_apply]
  rcases t 0 with x|i
  · simp
  · simp only [Sum.elim_inr,slotContract,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem adjoint_sub (A : Matrix I I ℝ) (b b' : SlotArray J (d+3)) :
    slotAdjoint A b-slotAdjoint A b'=slotAdjoint A (b-b') := by
  funext t
  simp only [slotAdjoint,Pi.sub_apply,return_sub,slotSym_sub,mul_sub]

/-- **`‖𝖱^*b‖≤(d+1)(d+2)(d+3)‖D_Ib‖`** with the equal-site position reading. -/
theorem adjoint_read_le (A : Matrix I I ℝ) (b : SlotArray J (d+3)) :
    ‖(WithLp.toLp 2 (slotAdjoint A b) : Ten J (d+1))‖ ≤
      ((d:ℝ)+1)*(d+2)*(d+3)*‖readL (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow A i)
        (WithLp.toLp 2 b : Ten J (d+3))‖ := by
  set c : ℝ := ((d:ℝ)+1)*(d+2)*(d+3)
  have hc : 0 ≤ c := by positivity
  have h2 : ‖(WithLp.toLp 2 (slotAdjoint A b) : Ten J (d+1))‖^2 ≤
      (c*‖readL (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow A i)
        (WithLp.toLp 2 b : Ten J (d+3))‖)^2 := by
    rw [norm_toLp_sq,mul_pow,norm_readL_sq,← return_read_sq]
    have e : ∀ t,slotAdjoint A b t^2=c^2*slotSym (slotReturnColumn A b) t^2 := by
      intro t; simp only [slotAdjoint,c]; ring
    simp only [e,← mul_sum]
    exact mul_le_mul_of_nonneg_left (slot_sym_contract _) (sq_nonneg _)
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

end general

section slab
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Uh" => hartreeEnergyRoot n M hν hg he hs
local notation "O" => slotObservable hν hg he
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "GR" => grV (n:=n) (M:=M) hν hg he
local notation "KG" => kgV (n:=n) (M:=M) hν hg he

/-- `‖𝖱^*b‖≤R√((d+4)!/(d+2)!)‖b‖` in `ℓ²`, from `physical_adjoint_size`. -/
theorem slab_adjoint_le {d : ℕ} {b : SlotArray J (d+4)} (hb : SlotSymmetric b) :
    ‖(WithLp.toLp 2 (slotAdjoint Uh⁻¹ b) : Ten J (d+2))‖ ≤
      raiseCost ν (d+1)*Real.sqrt (((d+4).factorial:ℝ)/(d+2).factorial)*
        ‖(WithLp.toLp 2 b : Ten J (d+4))‖ := by
  have h := physical_adjoint_size hν hg he hs hb
  have hV := slab_volume_pos (n:=n) (M:=M)
  have f1 : (0:ℝ)<(d+2).factorial := by positivity
  have f2 : (0:ℝ)<(d+4).factorial := by positivity
  have s1 : ∀ {k : ℕ} (a : SlotArray J k),slotSize (slabVolume n M) a=
      Real.sqrt ((k.factorial:ℝ)/slabVolume n M)*‖(WithLp.toLp 2 a : Ten J k)‖ := by
    intro k a
    rw [slotSize,slot_metric_self,← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 a : Ten J k)),
      ← Real.sqrt_mul (by positivity),norm_toLp_sq]
    congr 1; simp only [slotSq]; field_simp
  rw [s1,s1] at h
  have r0 : 0 ≤ raiseCost ν (d+1) := Real.sqrt_nonneg _
  have q1 : 0<Real.sqrt (((d+2).factorial:ℝ)/slabVolume n M) := Real.sqrt_pos.mpr (by positivity)
  have e : Real.sqrt (((d+4).factorial:ℝ)/slabVolume n M)=
      Real.sqrt (((d+4).factorial:ℝ)/(d+2).factorial)*Real.sqrt (((d+2).factorial:ℝ)/slabVolume n M) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [e] at h
  have : Real.sqrt (((d+2).factorial:ℝ)/slabVolume n M)*‖(WithLp.toLp 2 (slotAdjoint Uh⁻¹ b) : Ten J (d+2))‖ ≤
      Real.sqrt (((d+2).factorial:ℝ)/slabVolume n M)*(raiseCost ν (d+1)*Real.sqrt (((d+4).factorial:ℝ)/(d+2).factorial)*
        ‖(WithLp.toLp 2 b : Ten J (d+4))‖) := by linarith
  exact le_of_mul_le_mul_left this q1

set_option maxHeartbeats 1600000 in
/-- **le:gr-weak's `F_i` on the slab.** `F=𝖡_jx_j+ε𝖱x_{j-2}` (`j=2(i+1)+2`) obeys
`‖F‖≤2[√(1+εr)‖Π_j𝒦y‖/n+ε(j-1)j(j+1)‖D_Ix_{j+2}‖+O(ε²)]`, the descent read by
the equal-site position columns on the first three slots; the `O(ε²)` terms are
the true-Gram corrections. -/
theorem slab_F_bound {i : ℕ} (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r r₂ : ℝ} (hr : 0 ≤ r)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate Uh ν g ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Ph → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate Uh ν g ε r₂ O₂ E₂ Q₂)
    (hεN : 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O Uh alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O Uh a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O Uh ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H)) :
    ‖bOp (fun l => energyPositionRow Uh⁻¹ l) (energyDriftMatrix Uh)ᵀ ε (WithLp.toLp 2 a)+
        ε • (WithLp.toLp 2 (slotRaise Uh⁻¹ alo) : Ten J (2*(i+1)+2))‖ ≤
      2*(Real.sqrt (1+ε*r)*‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖/n+
        ε*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*
          ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow Uh⁻¹ l)
            (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖)+
        ε*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*
          (ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖))+
        ε^2*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
        3*ε^2*‖dSum (fun l => energyPositionRow Uh⁻¹ l)
          (pOp (fun l => energyPositionRow Uh⁻¹ l) (energyDriftMatrix Uh)ᵀ (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖+
        ε*(ε*r)*‖(WithLp.toLp 2 (slotRaise Uh⁻¹ alo) : Ten J (2*(i+1)+2))‖+
        3*ε^2*‖dSum (fun l => energyPositionRow Uh⁻¹ l) (WithLp.toLp 2 (slotRaise Uh⁻¹ alo) : Ten J (2*(i+1)+2))‖) := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).1
  have hM := graded_M_bound hν hg he hn m hm y inv hr hD hD₂ hlo elo ha emid hhi ehi
  have hI := slab_mOp_inv hν hg he hs hεN (bOp (fun l => energyPositionRow Uh⁻¹ l) (energyDriftMatrix Uh)ᵀ ε
    (WithLp.toLp 2 a)+ε • (WithLp.toLp 2 (slotRaise Uh⁻¹ alo) : Ten J (2*(i+1)+2)))
  -- the descent
  set w : SlotArray J (2*(i+2)+2) := fun t => ((E₂ (symC ahi hhi)).val t).re
  have hw : SlotSymmetric w := fun p t => by simp only [w]; rw [(E₂ (symC ahi hhi)).property p t]
  have hwd : SlotSymmetric (w-ahi) := fun p t => by simp only [Pi.sub_apply]; rw [hw p t,hhi p t]
  have hsplit : (WithLp.toLp 2 (slotAdjoint Uh⁻¹ w) : Ten J (2*(i+1)+2))=
      WithLp.toLp 2 (slotAdjoint Uh⁻¹ ahi)+WithLp.toLp 2 (slotAdjoint Uh⁻¹ (w-ahi)) := by
    rw [← adjoint_sub,← WithLp.toLp_add]; congr 1; abel
  have d1 := adjoint_read_le (d:=2*i+3) Uh⁻¹ ahi
  have d2 := slab_adjoint_le hν hg he hs (d:=2*i+2) hwd
  have d3 : ‖(WithLp.toLp 2 (w-ahi) : Ten J (2*(i+2)+2))‖ ≤ ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖ := by
    have h1 := reVec_sub_le (fun t => (E₂ (symC ahi hhi)).val t) ahi
    have h2 := hD₂.near (symC ahi hhi)
    rw [symC_cTen] at h2
    have e : cLength (cTen (WithLp.toLp 2 ahi : Ten J (2*(i+2)+2)))=‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖ :=
      cLength_ofReal ahi
    rw [e] at h2
    exact h1.trans h2
  have hdesc : ‖(WithLp.toLp 2 (slotAdjoint Uh⁻¹ w) : Ten J (2*(i+1)+2))‖ ≤
      (((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*
          ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow Uh⁻¹ l)
            (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖+
        raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*
          (ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add d1 (d2.trans ?_))
    exact mul_le_mul_of_nonneg_left d3 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hd' : ε*‖(WithLp.toLp 2 (slotAdjoint Uh⁻¹ (fun t => ((E₂ (symC ahi hhi)).val t).re)) :
      EuclideanSpace ℝ (Fin (2*(i+1)+2) → J))‖ ≤ ε*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*
          ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow Uh⁻¹ l)
            (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖+
        raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*
          (ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖)) := mul_le_mul_of_nonneg_left hdesc he
  linarith

end slab

end

end SlabHeat3D
