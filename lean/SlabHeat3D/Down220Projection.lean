import SlabHeat3D.New218Physical
import SlabHeat3D.Down195Board
import SlabHeat3D.Tower214Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+2)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "R" => Lp ℝ 2 G
local notation "O" => complexObservable p zero_le_one a W
local notation "P₁" => gibbsGradeProjection (n:=n) (M:=M) p zero_le_one a
local notation "Q₁" => gibbsNextGrade (n:=n) (M:=M) p zero_le_one a
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
open scoped ContDiff Interval

/-- Complex extension of the actual degree d+2 Gibbs projection used
in the finite balance (221). Both real components use the same projection. -/
def project220 (d : ℕ) : H →L[ℝ] H :=
  let L := (ι₀).comp (P₁ d)
  L.comp (Complex.reCLM.compLpL 2 G)+Complex.I • L.comp (Complex.imCLM.compLpL 2 G)

private theorem component220 (L : ℂ →L[ℝ] ℝ) (c : ℂ) (x : R) :
    L.compLpL 2 G (c • ι₀ x)=L c • x := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (c • ι₀ x),Lp.coeFn_smul c (ι₀ x),
    Complex.ofRealCLM.coeFn_compLpL x,Lp.coeFn_smul (L c) x] with z r h j q
  rw [r,h,Pi.smul_apply,j,q,Pi.smul_apply]
  change L (c*(x z:ℂ))=L c*x z
  rw [mul_comm,←Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

theorem project_embed220 (d : ℕ) (c : ℂ) (x : R) :
    project220 (M:=M) p a d (c • ι₀ x)=c • ι₀ (P₁ d x) := by
  simp only [project220,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,component220,map_smul,Complex.reCLM_apply,Complex.imCLM_apply]
  rw [←Complex.coe_smul,←Complex.coe_smul,smul_smul,mul_comm Complex.I,←add_smul,Complex.re_add_im]

theorem project_observable220 (x : X) :
    project220 p a k (O x)=O x := by
  have h (z : Q₁ k) (c : ℂ) : project220 p a k (c • ι₀ z.val)=c • ι₀ z.val := by
    rw [project_embed220,gibbsGradeProjection,Submodule.starProjection_eq_self_iff.mpr z.property]
  unfold complexObservable
  rw [map_add,h]
  simpa only [one_smul] using congrArg (fun u => u+Complex.I • ι₀
    (slotObservable p zero_le_one a W (Complex.im ∘ x)).val)
    (h (slotObservable p zero_le_one a W (Complex.re ∘ x)) 1)

theorem project_higher220 {d : ℕ}
    (sub : gibbsPolynomialSpace (n:=n) (M:=M) p zero_le_one a (k+2)≤
      gibbsPolynomialSpace p zero_le_one a d) (x : ComplexSlots J (d+2)) :
    project220 p a k (O x)=0 := by
  have h (z : Q₁ d) (c : ℂ) : project220 p a k (c • ι₀ z.val)=0 := by
    have q : P₁ k z.val=0 := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
      intro y hy
      rw [sub_zero]
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (sub hy.1) z.property.2
    rw [project_embed220,q,map_zero,smul_zero]
  unfold complexObservable
  rw [map_add,h,add_zero]
  simpa only [one_smul] using h (slotObservable p zero_le_one a W (Complex.re ∘ x)) 1

/-- Applying the projection to the generator of the actual finite frame
gives exactly its block, independently of the chosen frame. -/
theorem project_layer220 {B : ℝ} (z : GradeCurve (n:=n) (M:=M) p zero_le_one a B k)
    (d : ℕ) (r : ℝ) :
    project220 p a d (layerOutput p zero_le_one a z r)=layerBlock p zero_le_one a z d r := by
  rw [layerOutput,map_sum,layerBlock]
  apply sum_congr rfl
  intro i _
  unfold generatedVector
  rw [←real_trial_complex,project_embed220]
  rfl

end
end SlabHeat3D.EulerSum
