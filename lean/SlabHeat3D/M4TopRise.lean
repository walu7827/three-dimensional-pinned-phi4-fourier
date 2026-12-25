import SlabHeat3D.M4SelRiseAll
import SlabHeat3D.M4TrialPair
import SlabHeat3D.M4FirstGrade
import SlabHeat3D.M4TestFun

/-!
# M4: the last uncancelled rise, read by three position legs

technical.tex: "For unit input the last uncancelled rise costs `Ck\exp(C(k+1)^5-k^8/2)`." The top
level `m` of the trial rises once more, `nε𝖱Z_m`, and nothing cancels it. Its reading by the test
grade `h` two degrees up is `nε(j+2)!∑h\,E(𝖱Z_m)`. With `E≈1` and the adjoint of the rise
(`rise_adj_le`), the reading is at most `(d+1)` times the three-leg reading `d(h)` of le:gr-weak
times `‖Z_m‖`: the equal-site position columns of the rise are the zero-offset reading columns
(`epr_offCol`). So the cost is `nε·d(h)·‖Z_m‖`, with `d(h)≤n^{-1/2}`·coarse (`slab_gr_weak`) and
`∫‖Z_m‖` controlled by the damping `s_m≥e^{k^8}` (le:gr-sum) (`top_rise`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The plain rise reading of a symmetric test is bounded by the three-leg reading `d(h)`. -/
theorem rise_pair_dRead (d : ℕ) {h : SlotArray J (d+3)} (hh : SlotSymmetric h) (Z : SlotArray J (d+1)) :
    |∑ t,h t*slotRaise U⁻¹ Z t| ≤ ((d:ℝ)+1)*dRead U (WithLp.toLp 2 h : Ten J (d+3))*‖(WithLp.toLp 2 Z : Ten J (d+1))‖ := by
  set hv : Ten J (d+3) := WithLp.toLp 2 h
  set Zv : Ten J (d+1) := WithLp.toLp 2 Z
  have e1 : ∑ t,h t*slotRaise U⁻¹ Z t=⟪riseL U⁻¹ d Zv,hv⟫_ℝ := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,riseL,LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk,AddHom.coe_mk,hv,Zv]
  rw [e1,← ContinuousLinearMap.adjoint_inner_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have ha := rise_adj_le U⁻¹ d hv
  have hsym : (WithLp.toLp 2 (slotSym hv.ofLp) : Ten J (d+3))=hv := by
    simp only [hv]; rw [slotSym_of_symm hh]
  rw [hsym] at ha
  have hr : ‖readL (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow U⁻¹ i) hv‖ ≤ dRead U hv := by
    have := read_le_dRead U (firstThree d) (firstThree_inj d) (fun _ => false) (fun _ i => some i)
      (fun _ => optInj_some (n:=n) (M:=M)) hv
    simp only [epr_offCol hν hε hs] at this
    exact this
  have hd : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  calc ‖Zv‖*‖ContinuousLinearMap.adjoint (riseL U⁻¹ d) hv‖ ≤ ‖Zv‖*(((d:ℝ)+1)*dRead U hv) :=
        mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hr hd)) (norm_nonneg _)
    _ = _ := by ring

/-- **The last uncancelled rise.** For a symmetric test grade `h_{i+2}`, the reading `riseRd` of
the rise of level `i` is at most `|nε|(j+2)!` times `(j+1)d(h)‖Z_i‖` plus the `E-1` error. -/
theorem top_rise (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Z : ∀ i,SlotArray J (2*(i+1)+2)) (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) (hh : SlotSymmetric (h (i+2)))
    {ρ : ℝ} {O' : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {Q'}
    (hD : DiagonalGradeEstimate U ν 1 ε ρ O' (Eg (i+2)) Q') :
    |riseRd (ε:=ε) Eg U⁻¹ Z h i| ≤ |(n:ℝ)*ε| *(((2*(i+2)+2).factorial:ℝ)*
      ((((2*i+3:ℕ):ℝ)+1)*dRead U (WithLp.toLp 2 (h (i+2)) : Ten J (2*(i+2)+2))*
        ‖(WithLp.toLp 2 (Z i) : Ten J (2*(i+1)+2))‖+
      Real.sqrt (∑ t,h (i+2) t^2)*(ε*ρ*cLength (symC _ (slot_raise_symmetric U⁻¹ (Z i))).val))) := by
  unfold riseRd
  have g := gram_near_pair hD (h (i+2)) (symC _ (slot_raise_symmetric U⁻¹ (Z i)))
  simp only [re_symC] at g
  have rp := rise_pair_dRead hν hε hs (2*i+3) hh (Z i)
  set G := ∑ t,h (i+2) t*(((Eg (i+2)) (symC _ (slot_raise_symmetric U⁻¹ (Z i)))).val t).re
  set P := ∑ t,h (i+2) t*slotRaise U⁻¹ (Z i) t
  have hf : (0:ℝ) ≤ ((2*(i+2)+2).factorial:ℝ) := by positivity
  have : |G| ≤ |P|+|G-P| := by
    have := abs_add_le P (G-P); simpa using this
  rw [abs_mul ((n:ℝ)*ε),abs_mul _ G,abs_of_nonneg hf]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hf) (abs_nonneg _)
  have rp' : |P| ≤ (((2*i+3:ℕ):ℝ)+1)*dRead U (WithLp.toLp 2 (h (i+2)) : Ten J (2*(i+2)+2))*
      ‖(WithLp.toLp 2 (Z i) : Ten J (2*(i+1)+2))‖ := rp
  linarith

end
end SlabHeat3D
