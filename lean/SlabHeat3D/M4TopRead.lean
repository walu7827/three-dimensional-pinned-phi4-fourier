import SlabHeat3D.M4TopRise
import SlabHeat3D.M4WeakE
import SlabHeat3D.M4ReadGrade

/-!
# M4: the reading of the last rise, in the norms of the test

`top_rise` bounds the reading of the last rise by `|nε|(j+2)!` times
`(j+1)d(h)‖Z‖+\sqrt{∑h^2}\,ερ\,|𝖱Z|`. `top_read_le`: with `d(h)\le Λ_d` (le:gr-weak,
`dRead_test_le`), `‖O_jh‖\le N` (the test grade, `\le e^{c(i+3)}‖x‖_-`), the Gram bound
`j!(1-ερ)∑h^2\le‖O_jh‖^2` (`slotObs_norm_sq_ge`) and `|𝖱Z|\le c_𝖱‖Z‖` (`slab_raise_le`),
`|\mathrm{rise}_i|\le|nε|\big((j+2)!(j+1)Λ_d+\sqrt2\sqrt{(j+2)!}\,N\,ερ\,c_𝖱\big)‖Z_i‖`.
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

/-- **The reading of the last rise.** -/
theorem top_read_le (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Z : ∀ i,SlotArray J (2*(i+1)+2)) (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) (hh : SlotSymmetric (h (i+2)))
    {ρ : ℝ} {O' : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {Q'}
    (hD : DiagonalGradeEstimate U ν 1 ε ρ O' (Eg (i+2)) Q') (hερ0 : 0 ≤ ε*ρ) (hερ : ε*ρ ≤ 1/2)
    {Λd N : ℝ} (hdR : dRead U (WithLp.toLp 2 (h (i+2)) : Ten J (2*(i+2)+2)) ≤ Λd)
    (hN : ‖(slotObservable hν zero_le_one hε (d:=2*(i+2)) U (h (i+2))).val‖ ≤ N) :
    |riseRd (ε:=ε) Eg U⁻¹ Z h i| ≤ |(n:ℝ)*ε| *((((2*(i+2)+2).factorial:ℝ)*(((2*i+3:ℕ):ℝ)+1)*Λd+
      Real.sqrt 2*Real.sqrt ((2*(i+2)+2).factorial:ℝ)*N*(ε*ρ)*raiseCost ν (2*i+3))*
        ‖(WithLp.toLp 2 (Z i) : Ten J (2*(i+1)+2))‖) := by
  have ht := top_rise hν hε hs Eg Z h i hh hD
  set jf := ((2*(i+2)+2).factorial:ℝ) with hjf
  have hjf0 : 0 < jf := by rw [hjf]; exact_mod_cast Nat.factorial_pos _
  set Zn := ‖(WithLp.toLp 2 (Z i) : Ten J (2*(i+1)+2))‖
  have hZn : 0 ≤ Zn := norm_nonneg _
  -- the length of the rise
  have hR : cLength (symC _ (slot_raise_symmetric U⁻¹ (Z i))).val ≤ raiseCost ν (2*i+3)*Zn := by
    have e : cLength (symC _ (slot_raise_symmetric U⁻¹ (Z i))).val=
        ‖(WithLp.toLp 2 (slotRaise U⁻¹ (Z i)) : Ten J (2*(i+1)+2+2))‖ :=
      cLength_cSlots (n:=n) (M:=M) (WithLp.toLp 2 (slotRaise U⁻¹ (Z i)))
    rw [e]
    exact slab_raise_le hν hε hs (d:=2*i+3) (Z i)
  -- the size of the test grade
  have hsq : Real.sqrt (∑ t,h (i+2) t^2) ≤ Real.sqrt 2*N/Real.sqrt jf := by
    have h1 := slotObs_norm_sq_ge hν zero_le_one hε (i:=i+2) hD hh
    have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
    have h2 : jf*(1/2)*∑ t,h (i+2) t^2 ≤ N^2 := by
      have hs0 : 0 ≤ ∑ t,h (i+2) t^2 := sum_nonneg fun t _ => sq_nonneg _
      have : jf*(1/2)*∑ t,h (i+2) t^2 ≤ jf*(1-ε*ρ)*∑ t,h (i+2) t^2 := by
        apply mul_le_mul_of_nonneg_right _ hs0
        exact mul_le_mul_of_nonneg_left (by linarith) hjf0.le
      exact this.trans (h1.trans (pow_le_pow_left₀ (norm_nonneg _) hN 2))
    rw [Real.sqrt_le_left (by positivity),div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hjf0.le,
      le_div_iff₀ hjf0]
    nlinarith
  refine ht.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity : (0:ℝ) ≤ ((2*i+3:ℕ):ℝ)+1)) hZn
  have hsj : Real.sqrt jf*Real.sqrt jf=jf := Real.mul_self_sqrt hjf0.le
  have hsj0 : 0 < Real.sqrt jf := Real.sqrt_pos.2 hjf0
  have h2 : Real.sqrt (∑ t,h (i+2) t^2)*(ε*ρ*cLength (symC _ (slot_raise_symmetric U⁻¹ (Z i))).val) ≤
      Real.sqrt 2*N/Real.sqrt jf*(ε*ρ*(raiseCost ν (2*i+3)*Zn)) :=
    mul_le_mul hsq (mul_le_mul_of_nonneg_left hR hερ0) (mul_nonneg hερ0 (Real.sqrt_nonneg _)) (by
      have := (norm_nonneg _).trans hN; have := hsj0.le; positivity)
  have e : jf*(Real.sqrt 2*N/Real.sqrt jf*(ε*ρ*(raiseCost ν (2*i+3)*Zn)))=
      Real.sqrt 2*Real.sqrt jf*N*(ε*ρ)*raiseCost ν (2*i+3)*Zn := by
    have e1 : jf/Real.sqrt jf=Real.sqrt jf := by rw [div_eq_iff hsj0.ne',hsj]
    calc jf*(Real.sqrt 2*N/Real.sqrt jf*(ε*ρ*(raiseCost ν (2*i+3)*Zn)))
        = (jf/Real.sqrt jf)*(Real.sqrt 2*N*(ε*ρ*(raiseCost ν (2*i+3)*Zn))) := by ring
      _ = _ := by rw [e1]; ring
  calc jf*((((2*i+3:ℕ):ℝ)+1)*dRead U (WithLp.toLp 2 (h (i+2)) : Ten J (2*(i+2)+2))*Zn+
        Real.sqrt (∑ t,h (i+2) t^2)*(ε*ρ*cLength (symC _ (slot_raise_symmetric U⁻¹ (Z i))).val))
      ≤ jf*((((2*i+3:ℕ):ℝ)+1)*Λd*Zn+Real.sqrt 2*N/Real.sqrt jf*(ε*ρ*(raiseCost ν (2*i+3)*Zn))) :=
        mul_le_mul_of_nonneg_left (add_le_add hd h2) hjf0.le
    _ = _ := by rw [mul_add,e]; ring

end
end SlabHeat3D
