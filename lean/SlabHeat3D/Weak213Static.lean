import SlabHeat3D.Weak213Maps
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "X" => ComplexSlots J (k+2)
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "L" => equilibriumAction ν 1 ε
local notation "T" => harmonicAction U
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "W" => generatorMap213 (k:=k) (M:=M) p a s
local notation "A" => driftMap213 (k:=k) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)≤1/10)

def driftCost213 (ν : ℝ) (k : ℕ) (e : ℝ) :=
  Real.exp (fullGradeExponent ν 1*((↑(k+4:ℕ):ℝ)+1)^4)*(e*readingScale ν^2+e^2)+
  e*(√(2*((k+4).factorial:ℝ))*((↑(k+1:ℕ)+1)*√((1/ν^2)^3)))

private theorem power_ae213 {f : Phase n M → ℂ} {v : H} (h : (v : Phase n M → ℂ) =ᵐ[G] f) :
    ‖v‖/√V=√(testPower ν 1 ε f) := by
  have e : testPower ν 1 ε f=testPower ν 1 ε v := by
    unfold testPower
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with z hz using by rw [hz]
  rw [e,test_power_lp,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem grade_size213 {b : ℕ} (hb : k+2≤b)
    (h : ε*Real.exp (fullGradeExponent ν 1*((b:ℝ)+1)^4)≤1/10) (x : X) :
    ‖Z x‖/√V≤√(2*((k+2).factorial:ℝ))*layerSize x := by
  have le : diagonalStarExponent ν 1≤fullGradeExponent ν 1 :=
    (component_exponent_le p 1).trans (le_add_of_nonneg_right zero_le_one)
  have sm := diagonal_star_small le a h
  obtain ⟨F,E,Q,d⟩ := diagonal_drift_second_line (n:=n) (M:=M) (k:=k+1)
    p zero_le_one a s hb le_rfl sm
  let y : symmetricTensors J (k+2) := ⟨symSlots x,sym_mem196 x⟩
  rw [power_ae213 (grade_ae213 p a s x),←grade_sym199 p a s x,
    show O (symSlots x)=F y from physical_grade_eq p zero_le_one a (d.grade y)]
  exact (grade_star_transfer p zero_le_one a s d sm y).2.trans
    (mul_le_mul_of_nonneg_left (sym_layer_size x) (Real.sqrt_nonneg _))

include p a s in
/-- R24 (213) uses the full generator. Add the raised term back to
(176) and estimate the same-site reading on the whole input. -/
theorem drift_error213 (hn : 0<n) (h : budget) (x : X) :
    ‖(A-W : X →L[ℝ] H) x‖/√V≤driftCost213 ν k ε*layerSize x := by
  let y : symmetricTensors J (k+2) := ⟨symSlots x,sym_mem196 x⟩
  let z := (raisedTensor U⁻¹ y).val
  let v := gradeMap213 p a s z
  obtain ⟨F,E,Q,d,t⟩ := full_grade_comparison (n:=n) (M:=M) (k:=k+1) p zero_le_one a s hn
    (show k+2≤k+4 by omega) le_rfl h
  obtain ⟨u,⟨hu,_,r⟩,_⟩ := t y
  have ey : F y=O x := (physical_grade_eq p zero_le_one a (d.grade y)).symm.trans
    (grade_sym199 p a s x)
  have et : F (harmonicTensor U y)=O (T x) := by
    rw [←physical_grade_eq p zero_le_one a (d.grade _)]
    change O (T (symSlots x))=_
    rw [sym_action201,grade_sym199]
  have ev : O z=u := physical_grade_eq p zero_le_one a hu
  rw [ey,et,←ev] at r
  have ae : (⇑(W x-A x-(ε:ℂ) • v)) =ᵐ[G] L (O x)-O (T x)-(ε:ℂ) • O z := by
    have q : (⇑(A x)) =ᵐ[G] O (T x) := grade_ae213 p a s (T x)
    have b : (⇑v) =ᵐ[G] O z := grade_ae213 p a s z
    filter_upwards [Lp.coeFn_sub (W x-A x) ((ε:ℂ) • v),Lp.coeFn_sub (W x) (A x),
      Lp.coeFn_smul (ε:ℂ) v,generator_ae213 p a s x,q,b] with i l m j u₁ u₂ u₃
    simp only [l,Pi.sub_apply,m,j,Pi.smul_apply,u₁,u₂,u₃]
  have rz : layerSize z≤((↑(k+1:ℕ):ℝ)+1)*√((1/ν^2)^3)*layerSize x :=
    (direct_raise_size p zero_le_one a s y.val).trans
      (mul_le_mul_of_nonneg_left (sym_layer_size x) (by positivity))
  have up : ‖v‖/√V≤√(2*((k+4).factorial:ℝ))*layerSize z :=
    grade_size213 (k:=k+2) p a s le_rfl h z
  have pair := (pair196 p a s y.val).trans (mul_le_mul_of_nonneg_left (sym_layer_size x) (sq_nonneg _))
  rw [ContinuousLinearMap.sub_apply,norm_sub_rev]
  refine (div_le_div_of_nonneg_right (show ‖W x-A x‖≤‖W x-A x-(ε:ℂ) • v‖+‖(ε:ℂ) • v‖ by
    simpa only [sub_add_cancel] using norm_add_le (W x-A x-(ε:ℂ) • v) ((ε:ℂ) • v))
    (Real.sqrt_nonneg V)).trans ?_
  rw [add_div,power_ae213 ae,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,mul_div_assoc]
  refine (add_le_add (r.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left pair a)
      (mul_le_mul_of_nonneg_left (show cLength y.val/√V≤layerSize x from sym_layer_size x)
        (sq_nonneg ε))) (Real.exp_pos _).le))
    (mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_left rz (Real.sqrt_nonneg _))) a)).trans_eq ?_
  unfold driftCost213
  ring

end
end SlabHeat3D.EulerSum
