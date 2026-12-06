import SlabHeat3D.Clock211Grade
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
open scoped ContDiff
variable {k : ℕ}
local notation "O" => physicalGrade p zero_le_one a U

private theorem power211 (x : ComplexSlots J (k+2))
    (small : ε*Real.exp (fullGradeExponent ν 1*((↑(k+2:ℕ):ℝ)+1)^4)≤1/10) :
    √(testPower ν 1 ε (O (symSlots x))) ≤
      √(2*((k+2).factorial:ℝ))*layerSize x := by
  have le : diagonalStarExponent ν 1≤fullGradeExponent ν 1 :=
    (component_exponent_le p 1).trans (le_add_of_nonneg_right zero_le_one)
  have sm := diagonal_star_small le a small
  obtain ⟨A,E,Q,h⟩ := diagonal_drift_second_line (n:=n) (M:=M) (k:=k+1)
    p zero_le_one a s le_rfl le_rfl sm
  let y : symmetricTensors J (k+2) := ⟨symSlots x,sym_mem196 x⟩
  have e : O (symSlots x)=A y := physical_grade_eq p zero_le_one a (h.grade y)
  rw [e]
  exact (grade_star_transfer p zero_le_one a s h sm y).2.trans
    (mul_le_mul_of_nonneg_left (sym_layer_size x) (Real.sqrt_nonneg _))

/-- Choose one smooth weight before taking the board limit. The bound K
comes from (211) with the spatial polynomial already fixed. -/
theorem fixed_clock211 (k : ℕ) (hb : 0<B) (η K : ℝ) {δ : ℝ} (h : 0<δ) :
    ∃ g : ℝ → ℂ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 B ∧
      ∀ {n M : ℕ} [NeZero M] {ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4),
        0<n → ε*Real.exp (fullGradeExponent ν 1*((↑(k+2:ℕ):ℝ)+1)^4)≤1/10 →
        ∀ x : ComplexSlots (SlabCoord (Site n M)) (k+2),layerSize x≤K →
        ‖bracket196 p a s B η x - slabRead ν 1 ε B
          (fun r => complexObservable p zero_le_one a (hartreeEnergyRoot n M p zero_le_one a s)
            (g r • x))‖<δ := by
  let C := √(2*((k+2).factorial:ℝ))*|K|
  have cp : 0<C^2+1 := by positivity
  obtain ⟨g,c,d,t,w⟩ := smooth_weight211 hb η (show 0<δ^2/(C^2+1) by positivity)
  refine ⟨g,c,d,t,?_⟩
  intro n M _ ε p a s hn small x hx
  let f := physicalGrade p zero_le_one a (hartreeEnergyRoot n M p zero_le_one a s) (symSlots x)
  have m : MemLp f 2 (gibbs n M ν 1 ε) := temperate_complex_mem p zero_le_one a
    (grade_growth (physical_grade_spec p zero_le_one a _ _))
  have v : 0≤testPower ν 1 ε f :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) slab_volume_pos.le
  have r : √(testPower ν 1 ε f)≤C := (power211 p a s x small).trans
    (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self K)) (Real.sqrt_nonneg _))
  have b : testPower ν 1 ε f≤C^2 := by
    simpa only [Real.sq_sqrt v] using pow_le_pow_left₀ (Real.sqrt_nonneg _) r 2
  have q : (n:ℝ)/(n+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [slab_clock211 p a s]
  apply lt_of_pow_lt_pow_left₀ 2 h.le
  refine (source_clock_error211 p a hn hb.le η m c.continuous).trans_lt
    (lt_of_le_of_lt ?_ ((lt_div_iff₀ cp).mp w))
  apply mul_le_mul_of_nonneg_left _ (intervalIntegral.integral_nonneg hb.le (fun _ _ => sq_nonneg _))
  exact (mul_le_of_le_one_left v q).trans (b.trans (le_add_of_nonneg_right zero_le_one))

end
end SlabHeat3D.EulerSum
