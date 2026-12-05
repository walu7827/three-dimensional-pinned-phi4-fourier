import SlabHeat3D.ShortWeightedEstimate
import SlabHeat3D.ShortPhaseTest
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {ν B A H L G : ℝ} {n : ℕ}

/-- Uniform short interval estimate for any fixed exponent in R20.
The selected test cancels the phase of j, after integrating in η. -/
theorem short_density_mass (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 0≤H) {δ : ℝ} (hd : 0<δ) (lt : δ<1)
    {m : ℕ} (depth : (1-δ)/2<δ/4*m) :
    ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : DensityInput ν B A H L G n,
      (∫ t in Icc 0 (shortEnd δ n),‖x.density hν t‖)≤e n := by
  obtain ⟨c,p⟩ := short_weighted_estimate hν hb ha lp gp hp hd lt m
  refine ⟨fun n => L*(Real.sqrt B*(Real.sqrt 2*G))*shortCost c H δ m n,?_,?_⟩
  · simpa using (short_cost_zero c H hd depth).const_mul (L*(Real.sqrt B*(Real.sqrt 2*G)))
  filter_upwards [p,eventually_gt_atTop 0,sublinear_duration (by linarith : 1-δ<1) hb]
    with n q hn le
  intro x
  obtain ⟨w,hw,unit,size,eq⟩ := short_phase_test
    (by unfold shortEnd; positivity : 0≤shortEnd δ n) le (x.density_cont hν hb hn)
  exact eq.trans_le (q x w hw unit size)

/-- R21 §5 through (187). For δ=1/10 take m=19, hence k=20.
Both estimates hold on the same boards and the same signed density. -/
theorem density_intervals (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 1≤H) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      densityCut n≤B*n ∧ ∀ x : DensityInput ν B A H L G n,
      (∫ t in Icc 0 (densityCut n),‖x.density hν t‖)≤e n ∧
      (∫ t in Icc (densityCut n) (B*n),‖x.density hν t‖^2)≤C^2/n := by
  obtain ⟨e,z,p⟩ := short_density_mass hν hb ha lp gp (zero_le_one.trans hp)
    (δ:=1/10) (by norm_num) (by norm_num) (m:=19) (by norm_num)
  obtain ⟨c,cp,q⟩ := time_density_bound hν hb ha hp lp gp
  refine ⟨2*c,by positivity,e,z,?_⟩
  filter_upwards [p,q,eventually_gt_atTop 0,sublinear_duration (by norm_num : (9:ℝ)/10<1) hb]
    with n a b hn le
  refine ⟨le,fun x => ⟨?_,long_density_dual hn le (x.density_cont hν hb hn) cp (b x)⟩⟩
  rw [density_cut_short]
  exact a x

end
end SlabHeat3D
