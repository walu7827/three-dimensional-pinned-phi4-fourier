import SlabHeat3D.M4ReadSplit
import SlabHeat3D.M4ReadGrade

/-!
# M4: the damping term of one level, read by the test

`level_split` leaves at level `i` the artificial damping `S_i=j!\,s_i⟨h_{i+1},E\,Z_i⟩`, where
`O_jh_{i+1}=\Pi_{i+2}x`. By `read_grade_le` and `grV_le_lamI`,
`|S_i|\le\sqrt2(1+εr)e^{c(i+2)}‖x‖_-\,|s_i|\,‖\sqrt{j!}Z_i‖` (`damp_read_le`).
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- **The damping of one level, read by the test.** -/
theorem damp_read_le (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (m i : ℕ) (hi : i+1 ≤ m) (c : ℝ)
    (rg : ℝ) {Og : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Ph → ℂ)} {Eg Qg}
    (hD : DiagonalGradeEstimate (U) 1 1 ε rg Og Eg Qg) (hεr0 : 0 ≤ ε*rg) (hεr : ε*rg ≤ 1/2)
    (x : PS (2*(m+1))) (h : SlotArray J (2*(i+1)+2)) (hh : SlotSymmetric h)
    (eh : (O (U) h).val=((GR m ⟨i+1+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    let Z := zTTr hε hs b0 Hh sc a τ z χ C P i r
    let hZ : SlotSymmetric Z.ofLp := sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)
    |((2*(i+1)+2).factorial:ℝ)*(sc i*∑ t,h t*((Eg (symC _ hZ)).val t).re)| ≤
      Real.sqrt 2*(1+ε*rg)*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖)*(|sc i| * ‖facW i • Z‖) := by
  intro Z hZ
  have hN : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖ ≤
      Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖ := by
    have := grV_le_lamI one_pos zero_le_one hε m c ⟨i+1+1,by omega⟩ x
    have e : ‖(slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val‖=
        ‖(GR m ⟨i+1+1,by omega⟩ x : PS (2*(m+1)))‖ := by
      rw [show (slotObservable one_pos zero_le_one hε (d:=2*(i+1)) (U) h).val=_ from eh]; rfl
    rw [e]; convert this using 3
  have hr := read_grade_le one_pos zero_le_one hε hD hεr0 hεr hh hN hZ
  have hsq : Real.sqrt ((2*(i+1)+2).factorial:ℝ)*Real.sqrt (∑ t,Z.ofLp t^2)=‖facW i • Z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (facW_pos i).le,facW,EuclideanSpace.norm_eq]
    rw [show 2*(i+1)+2=2*i+4 by ring]
    congr 2; exact Finset.sum_congr rfl fun t _ => by rw [Real.norm_eq_abs,sq_abs]
  replace hr : |((2*(i+1)+2).factorial:ℝ)*∑ t,h t*((Eg (symC _ hZ)).val t).re| ≤
      Real.sqrt 2*(1+ε*rg)*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖)*‖facW i • Z‖ := by
    refine hr.trans_eq ?_; rw [← hsq]; rfl
  have e2 : ((2*(i+1)+2).factorial:ℝ)*(sc i*∑ t,h t*((Eg (symC _ hZ)).val t).re)=
      sc i*(((2*(i+1)+2).factorial:ℝ)*∑ t,h t*((Eg (symC _ hZ)).val t).re) := by ring
  rw [e2,abs_mul]
  calc |sc i| * |((2*(i+1)+2).factorial:ℝ)*∑ t,h t*((Eg (symC _ hZ)).val t).re|
      ≤ |sc i| * (Real.sqrt 2*(1+ε*rg)*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖)*‖facW i • Z‖) :=
        mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    _ = _ := by ring

end
end SlabHeat3D
