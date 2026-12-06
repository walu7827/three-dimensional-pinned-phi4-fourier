import SlabHeat3D.Down220Projection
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
local notation "Y" => ComplexSlots J (k+4)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
open scoped ContDiff Interval

open Fin.CommRing
open private zero_rows218 from SlabHeat3D.Pair218Mark

/-- Identify the witness in R22 (195) with the lower projection
of the actual generator. The other terms lie two and four grades above. -/
theorem projected_descent220 {x : symmetricTensors J (k+4)} {y : symmetricTensors J (k+2)}
    (h : IsDescent195 p zero_le_one a s x y) :
    project220 p a k (generatorMap213 p a s x.val)=Z y.val := by
  obtain ⟨q,_,eq⟩ := h
  let u := (raisedTensor W⁻¹ x).val
  have t : generatorMap213 p a s x.val-ε • gradeMap213 p a s u-
      gradeMap213 p a s q.val=Z y.val := by
    rw [←Complex.coe_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (generatorMap213 p a s x.val-(ε:ℂ) • gradeMap213 p a s u)
      (gradeMap213 p a s q.val),Lp.coeFn_sub (generatorMap213 p a s x.val)
      ((ε:ℂ) • gradeMap213 p a s u),Lp.coeFn_smul (ε:ℂ) (gradeMap213 p a s u),
      generator_ae213 p a s x.val,grade_ae213 p a s u,grade_ae213 p a s q.val,
      grade_ae213 p a s y.val] with z a₁ a₂ a₃ a₄ a₅ a₆ a₇
    rw [a₁,Pi.sub_apply,a₂,Pi.sub_apply,a₃,Pi.smul_apply,a₄,a₅,a₆,a₇]
    exact congrFun eq z
  have j := congrArg (project220 p a k) t
  simp only [map_sub,map_smul,grade_eq213] at j
  rw [project_higher220 p a s (gibbs_polynomial_space_nested p zero_le_one a (k+2)) u,
    project_higher220 p a s le_rfl q.val,project_observable220,smul_zero,sub_zero,sub_zero] at j
  rw [grade_eq213]
  exact j

/-- R22 (195) error in Gibbs L², before multiplication by n in (220). -/
def defect220 (d : ℕ) :
    ComplexSlots J (d+4) →L[ℝ] H :=
  (project220 p a d).comp (generatorMap213 p a s)-
    ε • (gradeMap213 p a s).comp (down218 W (d+1))

theorem defect_bound220 (hn : 0<n) (sm : ε*radius195 ν 1 (k+1)≤1/10)
    (small : budget) (x : Y) (sym : x ∈ symmetricTensors J (k+4)) :
    ‖defect220 p a s k x‖/Real.sqrt V≤Real.sqrt (2*((k+2).factorial:ℝ))*
      (ε^2*(pairCost195 ν 1 (k+1)*pairAtZero W⁻¹ x+
        ε*(sizeCost195 ν 1 (k+1)*layerSize x))) := by
  obtain ⟨y,h,q⟩ := board195 p zero_le_one a s hn sm ⟨x,sym⟩
  have eq := projected_descent220 (k:=k) p a s h
  change project220 p a k (generatorMap213 p a s x)=Z y.val at eq
  change ‖project220 p a k (generatorMap213 p a s x)-ε • Z (down218 W (k+1) x)‖/Real.sqrt V≤_
  rw [eq,←map_smul,←map_sub]
  refine (grade_size213 p a s (k:=k) le_rfl small _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [←Complex.coe_smul]
  exact q

theorem zero_pair220 {D : ℝ} (hn : 0<n) (dp : 0≤D) {x : Y}
    (h : reads215 W 0 x D) : pairAtZero W⁻¹ x≤D/Real.sqrt n := by
  rw [←pair_time_zero]
  apply pair_at_time_le _ _ _ (by positivity)
  intro e b c
  rw [←same195,zero_rows218]
  exact (le_div_iff₀' (by positivity : 0<Real.sqrt n)).mpr (h _ _ _)

end
end SlabHeat3D.EulerSum
