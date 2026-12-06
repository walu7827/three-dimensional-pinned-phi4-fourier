import SlabHeat3D.Same220Diagonal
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
local notation "O" => complexObservable p zero_le_one a W
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "P₁" => gibbsGradeProjection (n:=n) (M:=M) p zero_le_one a
local notation "Q₁" => gibbsNextGrade (n:=n) (M:=M) p zero_le_one a
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
open scoped ContDiff Interval

theorem project_lower220 (x : X) : project220 p a (k+2) (O x)=0 := by
  have h (z : Q₁ k) (c : ℂ) : project220 p a (k+2) (c • ι₀ z.val)=0 := by
    have q : P₁ (k+2) z.val=0 := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
      intro y hy
      rw [sub_zero]
      exact Submodule.inner_right_of_mem_orthogonal z.property.1 hy.2
    rw [project_embed220,q,map_zero,smul_zero]
  unfold complexObservable
  rw [map_add,h,add_zero]
  simpa only [one_smul] using h (slotObservable p zero_le_one a W (Complex.re ∘ x)) 1

/-- The diagonal coefficient in (175) gives exactly the same-degree
block of the generator in (221). Remove both orthogonal neighbours. -/
theorem projected_same220 (hn : 0<n) {o E q}
    (diag : DiagonalGradeEstimate (k:=k+3) W ν 1 ε (radius195 ν 1 (k+1)) o E q)
    (x : symmetricTensors J (k+4)) :
    project220 p a (k+2) (generatorMap213 p a s x.val)=gradeMap213 p a s (q x).val := by
  obtain ⟨y,hy⟩ := three_gibbs_grades p zero_le_one a hn W⁻¹
    (physical_energy_root_inverse p zero_le_one a s).1 diag.grade
    ((diag.projection x (q x)).mpr rfl) (physical_grade_spec p zero_le_one a W _)
  have eq := (physical_grade_eq p zero_le_one a hy).symm
  rw [←physical_grade_eq p zero_le_one a (diag.grade x),
    ←physical_grade_eq p zero_le_one a (diag.grade (q x))] at eq
  let u := (raisedTensor W⁻¹ x).val
  have t : generatorMap213 p a s x.val-ε • gradeMap213 p a s u-
      gradeMap213 p a s (q x).val=Z y.val := by
    rw [←Complex.coe_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (generatorMap213 p a s x.val-(ε:ℂ) • gradeMap213 p a s u)
      (gradeMap213 p a s (q x).val),Lp.coeFn_sub (generatorMap213 p a s x.val)
      ((ε:ℂ) • gradeMap213 p a s u),Lp.coeFn_smul (ε:ℂ) (gradeMap213 p a s u),
      generator_ae213 p a s x.val,grade_ae213 p a s u,grade_ae213 p a s (q x).val,
      grade_ae213 p a s y.val] with z a₁ a₂ a₃ a₄ a₅ a₆ a₇
    rw [a₁,Pi.sub_apply,a₂,Pi.sub_apply,a₃,Pi.smul_apply,a₄,a₅,a₆,a₇]
    exact congrFun eq z
  have j := congrArg (project220 p a (k+2)) t
  simp only [map_sub,map_smul,grade_eq213] at j
  rw [project_higher220 p a s le_rfl u,project_observable220,project_lower220,
    smul_zero,sub_zero,sub_eq_zero] at j
  rw [grade_eq213]
  exact j

end
end SlabHeat3D.EulerSum
