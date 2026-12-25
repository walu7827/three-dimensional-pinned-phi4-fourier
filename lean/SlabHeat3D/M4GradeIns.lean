import SlabHeat3D.M4DescRead

/-!
# M4: the same-degree part of a test grade

growing.tex, le:gr-identities line 4 with the recursion's insertions: at the test grade of a level
the diagonal reading (`level_split`, `diag_read`) and the insertion reading combine to
`b_0j!\,φ(𝒫Z)-b_0j!\,φ(𝒫Z_{P_*})-3nεj!⟨h,E𝖯Z⟩-b_0j!\,φ((6K_q)_{[j]}Z)` with `φ=testF`, up to the
second-order diagonal error and the static replacement `-D_*C^T↦6K_q` (`grade_same`). The mass shift
of `diag_q` is the leg action of `M_0=-D_*C^T` (`mass_cSum`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **The mass shift is the leg action of `-D_*C^T`.** -/
theorem mass_cSum {k : ℕ} (Dm : Matrix J J ℝ) (B : Matrix I I ℝ) (Z : Ten J (k+1)) :
    massShift194 Dm B (cSlots Z.ofLp)=cSlots (cSum (j:=k+1) (-(Dm*(energyDriftMatrix B)ᵀ)) Z).ofLp := by
  funext a
  unfold massShift194
  simp only [Pi.neg_apply,Finset.sum_apply,cSlots,cSum,ContinuousLinearMap.coe_sum',WithLp.ofLp_sum,
    Complex.ofReal_sum]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun h _ => ?_
  have : legOp (-(Dm*(energyDriftMatrix B)ᵀ)) h=-legOp (Dm*(energyDriftMatrix B)ᵀ) h := by
    rw [show -(Dm*(energyDriftMatrix B)ᵀ)=(-1:ℝ) • (Dm*(energyDriftMatrix B)ᵀ) by simp,legOp_smul]; exact neg_one_smul ℝ (legOp (Dm*(energyDriftMatrix B)ᵀ) h)
  rw [this]
  simp [leg194,cSlots]

/-- **The same-degree part of a test grade.** -/
theorem grade_same {ν g ε r b0 : ℝ} (hεr : 0 ≤ ε*r) (hb0 : b0=n*ε^2) {d : ℕ} {W0 : Matrix I I ℝ}
    {O : symmetricTensors J (d+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W0 ν g ε r O E Q) (h : SlotArray J (d+1)) (Dm K6 : Matrix J J ℝ)
    (Pc : Ten J (d+1) →L[ℝ] Ten J (d+1)) (Z ZP : Ten J (d+1)) (hZ : SlotSymmetric Z.ofLp)
    (hCZ : SlotSymmetric (cSum (j:=d+1) (energyDriftMatrix W0)ᵀ Z).ofLp)
    (hG : SlotSymmetric (Pc (Z-ZP)).ofLp) (hM : SlotSymmetric (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)) Z).ofLp)
    (hsel : ∀ p t,selectedDrift W0 W0⁻¹ (symC _ hZ).val (slotPerm p t)=selectedDrift W0 W0⁻¹ (symC _ hZ).val t) :
    let jf : ℝ := ((d+1).factorial:ℝ)
    let K := symC _ hZ
    let ys : symmetricTensors J (d+1) := ⟨selectedDrift W0 W0⁻¹ K.val,hsel⟩
    let ym := symC _ hM
    |(jf*((n:ℝ)*((∑ t,h t*((E (symC _ hCZ)).val t).re)-∑ t,h t*((E (Q K)).val t).re))+
        jf*(b0*∑ t,h t*((E (symC _ hG)).val t).re))-
      (b0*jf*testF E h (Pc Z)-b0*jf*testF E h (Pc ZP)-3*(n:ℝ)*ε*(jf*∑ t,h t*((E ys).val t).re)-
        b0*jf*testF E h (cSum (j:=d+1) K6 Z))| ≤
      jf*((n:ℝ)*(Real.sqrt (∑ t,h t^2)*((1+ε*r)*cLength ((Q K).val-harmonicAction W0 K.val-
          ((3*ε:ℝ):ℂ) • ys.val-((ε^2:ℝ):ℂ) • ym.val))))+
        |b0| *jf*(Real.sqrt (∑ t,h t^2)*(1+ε*r)*‖cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)-K6) Z‖) := by
  intro jf K ys ym
  have hjf : 0<jf := by positivity
  have hharm : symC _ hCZ=⟨harmonicAction W0 K.val,fun p t => harmonic_action_symmetric W0 K.property p t⟩ := by
    apply Subtype.ext; funext a
    simp only [symC,cSlots,harmonicAction,K]
    simp only [cSum,ContinuousLinearMap.coe_sum',WithLp.ofLp_sum,Finset.sum_apply,Complex.ofReal_sum]
    exact (sum_congr rfl fun h _ => driftLeg_ten W0 h Z a).symm
  have dr := diag_read hD h K (symC _ hCZ) ys ym
  rw [hharm] at dr
  simp only at dr
  have em : (∑ t,h t*((E ym).val t).re)=testF E h (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)) Z) :=
    (testF_sym E h _ hM).symm
  have eg : (∑ t,h t*((E (symC _ hG)).val t).re)=testF E h (Pc Z)-testF E h (Pc ZP) := by
    rw [← testF_sym E h _ hG,map_sub,map_sub]
  have es : testF E h (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)) Z)=testF E h (cSum (j:=d+1) K6 Z)+
      testF E h (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)-K6) Z) := by
    rw [← map_add]; congr 1
    simp only [cSum,legOp_sub,sum_sub_distrib,ContinuousLinearMap.sub_apply]; abel
  have tl := testF_le hεr hD h (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)-K6) Z)
  rw [em,es] at dr
  rw [eg,hharm]
  set A1 := ∑ t,h t*((E ⟨harmonicAction W0 K.val,fun p t => harmonic_action_symmetric W0 K.property p t⟩).val t).re
  set A2 := ∑ t,h t*((E (Q K)).val t).re
  set A3 := ∑ t,h t*((E ys).val t).re
  set B1 := testF E h (cSum (j:=d+1) K6 Z)
  set B2 := testF E h (cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)-K6) Z)
  set eD := Real.sqrt (∑ t,h t^2)*((1+ε*r)*cLength ((Q K).val-harmonicAction W0 K.val-
          ((3*ε:ℝ):ℂ) • ys.val-((ε^2:ℝ):ℂ) • ym.val))
  have key : (jf*((n:ℝ)*(A1-A2))+jf*(b0*(testF E h (Pc Z)-testF E h (Pc ZP))))-
      (b0*jf*testF E h (Pc Z)-b0*jf*testF E h (Pc ZP)-3*(n:ℝ)*ε*(jf*A3)-b0*jf*B1)=
      jf*(n:ℝ)*(A1-A2+3*ε*A3+ε^2*(B1+B2))-b0*jf*B2 := by rw [hb0]; ring
  rw [key]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  calc |jf*(n:ℝ)*(A1-A2+3*ε*A3+ε^2*(B1+B2))-b0*jf*B2|
      ≤ |jf*(n:ℝ)*(A1-A2+3*ε*A3+ε^2*(B1+B2))|+|b0*jf*B2| := abs_sub _ _
    _ ≤ jf*((n:ℝ)*eD)+|b0| *jf*(Real.sqrt (∑ t,h t^2)*(1+ε*r)*‖cSum (j:=d+1) (-(Dm*(energyDriftMatrix W0)ᵀ)-K6) Z‖) := by
        gcongr
        · rw [abs_mul,abs_mul,abs_of_pos hjf,abs_of_nonneg hn,mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dr hn) hjf.le
        · rw [abs_mul,abs_mul,abs_of_pos hjf,mul_assoc]
          exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tl hjf.le) (abs_nonneg _))
            (by ring)

end
end SlabHeat3D
