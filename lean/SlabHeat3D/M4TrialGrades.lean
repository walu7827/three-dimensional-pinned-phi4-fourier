import SlabHeat3D.M4GradeLoc

/-!
# M4: the trial regrouped by test grades

technical.tex, "To return to the microscopic equation": the level readings `levelRd_i` of
`trial_slab` are the same-degree part `s_i` (read at the grade of level `i`) plus the descent
`d_i` (read one grade lower). Regrouped by the test grade, the descent of level `0` meets the
quadratic part of `D_F`, the grade of level `i<m` collects `s_i+d_{i+1}` (`grade_same`,
`grade_desc`, `grade_combine`), and the top level keeps `s_m` with the last rise
(`levelRd_split`, `grades_sum`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **Regrouping by test grade**: `∑_{i≤m}(s_i+d_i)=d_0+∑_{i<m}(s_i+d_{i+1})+s_m`, and a bound
`|s_i+d_{i+1}-g_i|≤e_i` on every grade below the top gives the sum up to `∑e_i`. -/
theorem grades_sum (s d g e : ℕ → ℝ) (m : ℕ) (h : ∀ i < m,|s i+d (i+1)-g i| ≤ e i) :
    |∑ i ∈ range (m+1),(s i+d i)-(d 0+∑ i ∈ range m,g i+s m)| ≤ ∑ i ∈ range m,e i := by
  have reg : ∀ m : ℕ,∑ i ∈ range (m+1),(s i+d i)=d 0+∑ i ∈ range m,(s i+d (i+1))+s m := by
    intro m
    induction m with
    | zero => simp; ring
    | succ k ih => rw [sum_range_succ,ih,sum_range_succ]; ring
  rw [reg,show d 0+∑ i ∈ range m,(s i+d (i+1))+s m-(d 0+∑ i ∈ range m,g i+s m)=
      ∑ i ∈ range m,(s i+d (i+1)-g i) by rw [sum_sub_distrib]; ring]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_range.1 hi))

/-- **A level reading is its same-degree part plus its descent.** -/
theorem levelRd_split {ε : ℝ} (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1)) (A : Matrix I I ℝ)
    (Z Y : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i)) (hY : ∀ i,SlotSymmetric (Y i))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    levelRd (ε:=ε) Eg Qg A Z Y hZ hY h i=
      (((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (symC (Y i) (hY i))).val t).re-
        (n:ℝ)*(((2*(i+1)+2).factorial:ℝ)*∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC (Z i) (hZ i)))).val t).re))+
      ((n:ℝ)*ε)*(((2*(i+1)+2).factorial:ℝ)*∑ t,slotRaise A (h i) t*((Eg (i+1) (symC (Z i) (hZ i))).val t).re) := by
  unfold levelRd; ring

/-- **One test grade, all parts**: the same-degree part of level `i` and the descent of level
`i+1`, read at the grade of level `i`, are `b_0j!\,φ(𝒫Z-B_{\rm loc}Z)-b_0j!\,φ(𝒫Z_{P_*})` minus the
selected-drift and two-leg readings, up to the errors of `grade_same` and `grade_desc`. -/
theorem grade_full (U : Matrix I I ℝ) {T : ℝ} (hT : 0 ≤ T) {ν g ε r r' b0 : ℝ} (hεr : 0 ≤ ε*r)
    (hb0 : b0=n*ε^2) {d : ℕ} {W1 A : Matrix I I ℝ}
    {O : symmetricTensors J (d+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν g ε r O E Q)
    {O' : symmetricTensors J (d+2+1) →ₗ[ℂ] (Phase n M → ℂ)} {E' Q'}
    (hD' : DiagonalGradeEstimate W1 ν g ε r' O' E' Q')
    {h : SlotArray J (d+1)} (hh : SlotSymmetric h) (Dmm : Matrix J J ℝ)
    (Pc : Ten J (d+1) →L[ℝ] Ten J (d+1)) (Z ZP : Ten J (d+1)) (hZ : SlotSymmetric Z.ofLp)
    (hCZ : SlotSymmetric (cSum (j:=d+1) (energyDriftMatrix U)ᵀ Z).ofLp)
    (hG : SlotSymmetric (Pc (Z-ZP)).ofLp) (hM : SlotSymmetric (cSum (j:=d+1) (-(Dmm*(energyDriftMatrix U)ᵀ)) Z).ofLp)
    (hsel : ∀ p t,selectedDrift U U⁻¹ (symC _ hZ).val (slotPerm p t)=selectedDrift U U⁻¹ (symC _ hZ).val t)
    (Zh : Ten J (d+3)) (hZh : SlotSymmetric Zh.ofLp) {eD : ℝ}
    (hdesc : ‖((n:ℝ)*ε) • descL A d Zh+b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=d+1) (returnMatrix203 U t) :
      Ten J (d+1) →L[ℝ] Ten J (d+1)))) Z‖ ≤ eD) :
    let jf : ℝ := ((d+1).factorial:ℝ)
    let K := symC _ hZ
    let ys : symmetricTensors J (d+1) := ⟨selectedDrift U U⁻¹ K.val,hsel⟩
    let ym := symC _ hM
    let Tr := ∫ t in (0)..T,((6:ℝ) • (cSum (j:=d+1) (returnMatrix203 U t) : Ten J (d+1) →L[ℝ] Ten J (d+1)))
    |(jf*((n:ℝ)*((∑ t,h t*((E (symC _ hCZ)).val t).re)-∑ t,h t*((E (Q K)).val t).re))+
        jf*(b0*∑ t,h t*((E (symC _ hG)).val t).re))+
      ((n:ℝ)*ε)*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((E' (symC _ hZh)).val t).re)-
      (b0*jf*testF E h (Pc Z-cSum (j:=d+1) (Bloc U T) Z)-b0*jf*testF E h (Pc ZP)-
        3*(n:ℝ)*ε*(jf*∑ t,h t*((E ys).val t).re)-
        3*ε*(((n:ℝ)*ε)*(((d+3).factorial:ℝ)*∑ t,slotRaise A h t*((allPairs W1⁻¹ (symC _ hZh).val) t).re)))| ≤
      (jf*((n:ℝ)*(Real.sqrt (∑ t,h t^2)*((1+ε*r)*cLength ((Q K).val-harmonicAction U K.val-
          ((3*ε:ℝ):ℂ) • ys.val-((ε^2:ℝ):ℂ) • ym.val))))+
        |b0| *jf*(Real.sqrt (∑ t,h t^2)*(1+ε*r)*‖cSum (j:=d+1) (-(Dmm*(energyDriftMatrix U)ᵀ)-(6:ℝ) • kernel197 U 0 false) Z‖))+
      (|(n:ℝ)*ε| *(((d+3).factorial:ℝ)*(Real.sqrt (∑ t,slotRaise A h t^2)*(ε^2*r'*cLength (symC _ hZh).val)))+
        jf*(Real.sqrt (∑ t,h t^2)*eD)+|b0| *jf*(Real.sqrt (∑ t,h t^2)*(ε*r*‖Tr Z‖))) := by
  intro jf K ys ym Tr
  have hs := grade_same hεr hb0 hD h Dmm ((6:ℝ) • kernel197 U 0 false) Pc Z ZP hZ hCZ hG hM hsel
  have hd := grade_desc (c:=(n:ℝ)*ε) (A:=A) hεr hD hD' hh Zh hZh Z Tr hdesc
  exact grade_combine U hT (testF E h) Pc Z ZP (Xs:=_) (Xd:=_) (b0:=b0) (jf:=jf) hs (by
    convert hd using 3)

end
end SlabHeat3D
