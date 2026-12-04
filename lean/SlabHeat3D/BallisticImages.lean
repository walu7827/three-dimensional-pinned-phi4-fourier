import SlabHeat3D.TransverseImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- Choose the number of retained translates before the transverse
period. Their complement costs an exponential even after complex time
oscillations lose exp((1+1/r)t) on the shifted contours. -/
theorem ballistic_image_window {r K T : ℝ} (rp : 0<r) (kp : 0≤K) (tp : 0≤T) :
    ∃ (H : ℕ) (D C : ℝ),0<D ∧ 0<C ∧
    ∀ (M : ℕ) (t : ℝ),0≤t → t≤T*M → ∀ z : ℂ,
      ‖z‖≤boxTail r (K*Real.exp ((1+1/r)*t)) H M →
      ‖z‖≤D*Real.exp (-(M:ℝ)) ∧ (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  let W := 1+1/r
  have wp : 0<W := by unfold W; positivity
  obtain ⟨H,hh⟩ := exists_nat_ge (2*(W*T+1)/r)
  have cut := (div_le_iff₀ rp).mp hh
  let U := 1+((nearImages H).card:ℝ)
  have up : 0<U := by unfold U; positivity
  have mp : 0≤ imageMass r := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  let D := 1+U*K*imageMass r
  have dp : 0<D := by unfold D; positivity
  obtain ⟨C,cp,weighted⟩ := ballistic_weighted_error tp zero_lt_one zero_lt_one dp zero_lt_one
  refine ⟨H,D,C,dp,cp,?_⟩
  intro M t ht hw z hz
  have exp : W*t+ -r*H*M/2≤ -(M:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hw wp.le,
      mul_le_mul_of_nonneg_right cut (by positivity : (0:ℝ)≤M)]
  have e : ‖z‖≤D*Real.exp (-(M:ℝ)) := calc
    _ ≤ U*(K*Real.exp (W*t)*Real.exp (-r*H*M/2)*imageMass r) := hz
    _ = U*K*imageMass r*Real.exp (W*t+ -r*H*M/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) (Real.exp_le_exp.mpr exp)
      (Real.exp_pos _).le dp.le
  refine ⟨e,weighted M t z ht hw ?_⟩
  simpa only [neg_mul,one_mul] using e.trans (le_add_of_nonneg_right (Real.exp_pos (-t)).le)

end
end SlabHeat3D
