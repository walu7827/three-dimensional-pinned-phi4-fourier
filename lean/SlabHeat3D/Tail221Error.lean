import SlabHeat3D.Tail221Balance
import SlabHeat3D.Tail221Projection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {B : ℝ}

local notation "G" => gibbs n M ν 1 ε
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (M:=M) p a s
local notation "L" => generatorMap213 (M:=M) p a s
local notation "R" => project220 (M:=M) p a
local notation "T" => ComplexSlots J (k+4)
local notation "E" => Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)

local notation "O₀" => physicalGrade p zero_le_one a W

open private power_ae213 from SlabHeat3D.Weak213Static

/-- Project the full (176) error itself. This keeps the small two-leg
reading and removes the raise exactly in both projections. -/
theorem projected221 (hn : 0<n) (h : ε*E≤1/10) (x : T) {b : ℝ} (bp : 0≤b)
    (read : reads215 W 0 x b) :
    let e := E*(ε*(b/Real.sqrt n)+ε^2*layerSize x)
    ‖R (k+2) (L x)-Z (harmonicAction W x)‖/Real.sqrt V≤e ∧
    ‖R k (L x)‖/Real.sqrt V≤e := by
  dsimp only
  let y : symmetricTensors J (k+4) := ⟨symSlots x,sym_mem196 x⟩
  let z := (raisedTensor W⁻¹ y).val
  let v := gradeMap213 p a s z
  obtain ⟨f,e,q,d,t⟩ := full_grade_comparison (n:=n) (M:=M) (k:=k+3) p zero_le_one a s hn
    (show k+4≤k+4 by omega) le_rfl h
  obtain ⟨u,⟨hu,_,r⟩,_⟩ := t y
  have ey : f y=O₀ x := (physical_grade_eq p zero_le_one a (d.grade y)).symm.trans
    (grade_sym199 p a s x)
  have et : f (harmonicTensor W y)=O₀ (harmonicAction W x) := by
    rw [←physical_grade_eq p zero_le_one a (d.grade _)]
    change O₀ (harmonicAction W (symSlots x))=_
    rw [sym_action201,grade_sym199]
  have ev : O₀ z=u := physical_grade_eq p zero_le_one a hu
  rw [ey,et,←ev] at r
  have ae : (⇑(L x-driftMap213 p a s x-(ε:ℂ) • v)) =ᵐ[G] equilibriumAction ν 1 ε (O₀ x)-O₀ (harmonicAction W x)-(ε:ℂ) • O₀ z := by
    have q : (⇑(driftMap213 p a s x)) =ᵐ[G] O₀ (harmonicAction W x) := grade_ae213 p a s (harmonicAction W x)
    have b : (⇑v) =ᵐ[G] O₀ z := grade_ae213 p a s z
    filter_upwards [Lp.coeFn_sub (L x-driftMap213 p a s x) ((ε:ℂ) • v),Lp.coeFn_sub (L x) (driftMap213 p a s x),
      Lp.coeFn_smul (ε:ℂ) v,generator_ae213 p a s x,q,b] with i l m j u₁ u₂ u₃
    simp only [l,Pi.sub_apply,m,j,Pi.smul_apply,u₁,u₂,u₃]
  let err := L x-driftMap213 p a s x-ε • v
  have bd : ‖err‖/Real.sqrt V≤E*(ε*(b/Real.sqrt n)+ε^2*layerSize x) := by
    unfold err
    rw [←Complex.coe_smul,power_ae213 ae]
    exact r.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (zero_pair220 p a s hn bp (read.sym hn)) a)
      (mul_le_mul_of_nonneg_left (sym_layer_size x) (sq_nonneg ε))) (Real.exp_pos _).le)
  have g (j : ℕ) := (div_le_div_of_nonneg_right (contraction221 p a j err)
    (Real.sqrt_nonneg V)).trans bd
  have eq : driftMap213 p a s x=Z (harmonicAction W x) := rfl
  have same := g (k+2)
  have down := g k
  simp only [err,eq,v,map_sub,map_smul,grade_eq213] at same down
  rw [project_observable220,project_higher220 p a s le_rfl z,smul_zero,sub_zero] at same
  rw [project_higher220 p a s le_rfl (harmonicAction W x),
    project_higher220 p a s (gibbs_polynomial_space_nested p zero_le_one a (k+2)) z,
    smul_zero,sub_zero,sub_zero] at down
  rw [grade_eq213]
  exact ⟨same,down⟩

end
end SlabHeat3D.EulerSum
