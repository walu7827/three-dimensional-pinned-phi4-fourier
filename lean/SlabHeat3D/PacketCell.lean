import SlabHeat3D.PacketFactors
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open scoped Interval

variable {d : ℕ} [NeZero d]

/-- Unit-coordinate cell with left endpoint j/d. Transverse
coordinates are converted to radians only when reading the symbol. -/
def meshMean (j : Fin d) (f : ℝ → ℂ) :=
  (d:ℂ)*(∫ t in (j.val:ℝ)/d..((j.val:ℝ)+1)/d,f t)

omit [NeZero d] in
@[fun_prop] theorem mesh_continuous {X : Type*} [TopologicalSpace X] (j : Fin d)
    {f : X → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => meshMean j (f x)) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _)

theorem mesh_bounds (j : Fin d) :
    0≤(j.val:ℝ)/d ∧ (j.val:ℝ)/d≤((j.val:ℝ)+1)/d ∧ ((j.val:ℝ)+1)/d≤1 := by
  have p : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  refine ⟨by positivity,div_le_div_of_nonneg_right (by linarith) p.le,(div_le_one p).2 ?_⟩
  exact_mod_cast j.isLt

theorem mesh_bound (j : Fin d) {f : ℝ → ℂ} {G : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1,‖f x‖≤G) : ‖meshMean j f‖≤G := by
  obtain ⟨a,b,c⟩ := mesh_bounds j
  rw [meshMean,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(j.val:ℝ)/d) (b:=((j.val:ℝ)+1)/d) (f:=f) (C:=G) (fun x hx => ?_)) (Nat.cast_nonneg d)).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr b)]
    have p : (d:ℝ)≠0 := by exact_mod_cast NeZero.ne d
    field_simp
    ring
  · rw [uIoc_of_le b] at hx
    exact h x ⟨a.trans hx.1.le,hx.2.trans c⟩

/-- Jensen on each cell, summed with counting measure. -/
theorem mesh_energy {f : ℝ → ℂ} (hf : Continuous f) :
    (∑ j : Fin d,‖meshMean j f‖^2)≤(d:ℝ)*(∫ x in (0:ℝ)..1,‖f x‖^2) := by
  have p : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  let a := fun j : ℕ => (j:ℝ)/d
  have s := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=d)
    (fun _ _ => (hf.norm.pow 2).intervalIntegrable (μ:=volume) _ _)
  rw [←Fin.sum_univ_eq_sum_range,show a 0=0 by simp [a],show a d=1 from div_self p.ne'] at s
  rw [←s,mul_sum]
  apply sum_le_sum
  intro j _
  let m := ‖meshMean j f‖
  have b : a j.val≤a (j.val+1) := by simpa [a] using (mesh_bounds j).2.1
  have e : (d:ℝ)*(a (j.val+1)-a j.val)=1 := by simp [a]; field_simp; ring
  have h : m≤(d:ℝ)*(∫ x in a j.val..a (j.val+1),‖f x‖) := by
    have q := mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (f:=f) (μ:=volume) b) p.le
    simpa [m,meshMean,a] using q
  have q := intervalIntegral.integral_mono_on (f:=fun x => 2*m*‖f x‖) (g:=fun x => ‖f x‖^2+m^2) b
    ((continuous_const (y:=2*m) |>.mul hf.norm).intervalIntegrable (μ:=volume) _ _)
    (((hf.norm.pow 2).add (continuous_const (y:=m^2))).intervalIntegrable _ _)
    (fun x _ => by nlinarith only [sq_nonneg (‖f x‖-m)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hf.norm.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at q
  change m^2≤_
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤m from norm_nonneg _),
    mul_le_mul_of_nonneg_left q p.le,congrArg (·*m^2) e]

end
end SlabHeat3D
