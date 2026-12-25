import SlabHeat3D.M4FirstSrc

/-!
# M4: the lowest test grade, the first descent against `D_nC`

technical.tex, end of the proof of (weak), and growing.tex le:gr-identities, first line
`n𝖫_{2,4}Z_{0,0}=-b_0χD_nF`: the descent of level zero, read by the quadratic test grade
`h_0=X` through the true Gram operator `E_4`, cancels the term `χb_0\,2!⟨X,E_2D_nC⟩` left by
`trial_dF`, up to `E_4-1`, `E_2-1`, the time shift and window of `level0_dn`, and the
insertions `l≥1` (paid through `‖nε𝖣^↓Z_{0,l}‖`, `src_alloc_slab`). This is the slot form,
without the polynomial trial (`first_grade`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin MeasureTheory intervalIntegral Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- The two-slot pairing is the matrix pairing. -/
theorem matSlot_pair (X Y : Matrix J J ℝ) : ∑ t,matSlot X t*matSlot Y t=∑ a,∑ b,X a b*Y a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => J) _ _ fun t => by simp [matSlot,piFinTwoEquiv]

omit [NeZero M] in
/-- The real part of a symmetrized real array is the array. -/
theorem re_symC {d : ℕ} {b : SlotArray J (d+1)} (hb : SlotSymmetric b) (t : Fin (d+1) → J) :
    ((symC b hb).val t).re=b t := by simp [symC,cSlots]

section first
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

/-- **The lowest test grade.** For `Z_0=nε\,∫_0^re^{(r-u)(n𝖢_4-s)}χ(u)𝖱_2C\,du+Z_r` and a symmetric
`X`, the descent reading `nε\,4!∑(𝖱X)E_4Z_0` minus `χ(r)\,nε^2\,2!∑XE_2D_nC` is bounded by the
`E_4-1` and `E_2-1` errors, `(nε)^2` times the `level0_dn` error, and `2‖X‖‖nε𝖣^↓Z_r‖`. -/
theorem first_grade (hn : 0<n) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    {L0 L1 sd K B r ρ0 ρ1 β : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sd) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    {O₂ : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₂ Q₂}
    (hD0 : DiagonalGradeEstimate U 1 1 ε ρ0 O₂ E₂ Q₂)
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD1 : DiagonalGradeEstimate U 1 1 ε ρ1 O₄ E₄ Q₄)
    (X C : Matrix J J ℝ) (hX : ∀ a b,X a b=X b a)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs X C t| ≤ K*(1+a)^(-((1:ℝ)/6)))
    (Zr : Ten J 4) (hβ : ‖((n:ℝ)*ε) • descL U⁻¹ 1 Zr‖ ≤ β)
    (h00 : SlotSymmetric (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (fun u => χ u • r2T U⁻¹ C) r).ofLp)
    (hZ : SlotSymmetric (((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1) (fun u => χ u • r2T U⁻¹ C) r+Zr).ofLp)
    (hDn : SlotSymmetric (matSlot (physicalFourthReturn one_pos zero_le_one hε hs C))) :
    |(n:ℝ)*ε*(((2*(0+1)+2).factorial:ℝ)*∑ t,slotRaise U⁻¹ (matSlot X) t*
        ((E₄ (symC _ hZ)).val t).re)-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,matSlot X t*((E₂ (symC _ hDn)).val t).re))| ≤
      |(n:ℝ)*ε| *(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ1*cLength (symC _ hZ).val)))+
      ((n:ℝ)*ε)^2*((6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n)+
      2*(β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖)+
      |χ r*((n:ℝ)*ε^2)| *(2*(Real.sqrt (∑ t,matSlot X t^2)*(ε*ρ0*cLength (symC _ hDn).val))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set A := (n:ℝ) • cSum (j:=4) (D)ᵀ-sd • 1
  set Z00 := duh A (fun u => χ u • r2T U⁻¹ C) r
  set sR := slotRaise U⁻¹ (matSlot X)
  set Dn := physicalFourthReturn one_pos zero_le_one hε hs C
  have f4 : ((2*(0+1)+2).factorial:ℝ)=24 := by norm_num [Nat.factorial]
  have f2 : ((2*0+2).factorial:ℝ)=2 := by norm_num [Nat.factorial]
  rw [f4,f2]
  -- `E_4-1`
  have g1 := gram_near_pair hD1 sR (symC _ hZ)
  simp only [re_symC] at g1
  -- `E_2-1`
  have g0 := gram_near_pair hD0 (matSlot X) (symC _ hDn)
  simp only [re_symC] at g0
  -- the split of the plain reading
  have sp : ∑ t,sR t*(((n:ℝ)*ε) • Z00+Zr).ofLp t=((n:ℝ)*ε)*slotPair sR Z00.ofLp+∑ t,sR t*Zr.ofLp t := by
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
      slotPair,mul_sum]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  -- level `(0,0)` against `D_n`
  have rp := raise_pair U⁻¹ hX h00
  have l0 := level0_dn hε hs hn hχ hχ' hL0 hL1 hsd hK hB hr hrB X C hX (r2T U⁻¹ C) (toF_r2T U⁻¹ C) tail
  have e00 : 24*slotPair sR Z00.ofLp=fourthTensorPair (energyR2 U⁻¹ X) (toF Z00) := by
    rw [rp]; simp only [fourthTensorPair,toF_apply]; norm_num [Nat.factorial]
  -- the insertions
  have rd := raise_desc U⁻¹ X Zr
  have cs : |((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)| ≤
      β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖ := by
    rw [← real_inner_smul_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  -- the `D_n` pairing
  have qp : quadraticTensorPair X Dn=2*∑ t,matSlot X t*matSlot Dn t := by
    rw [matSlot_pair]; simp [quadraticTensorPair,Nat.factorial]
  set G4 := ∑ t,sR t*((E₄ (symC _ hZ)).val t).re
  set G2 := ∑ t,matSlot X t*((E₂ (symC _ hDn)).val t).re
  set P4 := ∑ t,sR t*(((n:ℝ)*ε) • Z00+Zr).ofLp t
  set P2 := ∑ t,matSlot X t*matSlot Dn t
  set L := fourthTensorPair (energyR2 U⁻¹ X) (toF Z00)
  set Dv := χ r/n*quadraticTensorPair X Dn
  have key : (n:ℝ)*ε*(24*G4)-χ r*((n:ℝ)*ε^2*(2*G2))=
      (n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)+
      2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)))-
      χ r*((n:ℝ)*ε^2)*(2*(G2-P2)) := by
    simp only [P4,sp,Dv,qp]
    rw [← e00,rd]
    field_simp
    ring
  rw [key]
  have t1 : |(n:ℝ)*ε*(24*(G4-P4))| ≤ |(n:ℝ)*ε| *(24*(Real.sqrt (∑ t,sR t^2)*(ε*ρ1*cLength (symC _ hZ).val))) := by
    rw [abs_mul _ (24*(G4-P4)),abs_mul 24,abs_of_pos (by norm_num : (0:ℝ)<24)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 (by norm_num)) (abs_nonneg _)
  have t2 : |((n:ℝ)*ε)^2*(L-Dv)| ≤ ((n:ℝ)*ε)^2*((6/5*((L1+sd*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+
      L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left l0 (sq_nonneg _)
  have t3 : |2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr) (WithLp.toLp 2 (matSlot X) : Ten J 2)))| ≤
      2*(β*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖) := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left cs (by norm_num)
  have t4 : |χ r*((n:ℝ)*ε^2)*(2*(G2-P2))| ≤
      |χ r*((n:ℝ)*ε^2)| *(2*(Real.sqrt (∑ t,matSlot X t^2)*(ε*ρ0*cLength (symC _ hDn).val))) := by
    rw [abs_mul _ (2*(G2-P2)),abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g0 (by norm_num)) (abs_nonneg _)
  have := abs_add_le ((n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)) (2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr)
    (WithLp.toLp 2 (matSlot X) : Ten J 2))))
  have := abs_add_le ((n:ℝ)*ε*(24*(G4-P4))) (((n:ℝ)*ε)^2*(L-Dv))
  have := abs_sub ((n:ℝ)*ε*(24*(G4-P4))+((n:ℝ)*ε)^2*(L-Dv)+2*(-(((n:ℝ)*ε)*inner ℝ (descL U⁻¹ 1 Zr)
    (WithLp.toLp 2 (matSlot X) : Ten J 2)))) (χ r*((n:ℝ)*ε^2)*(2*(G2-P2)))
  linarith

end first
end
end SlabHeat3D
