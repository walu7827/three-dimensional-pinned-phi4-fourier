import SlabHeat3D.PhysicalForcingLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Value of the smooth multiplier at the carrier, before the envelope
and scalar phase. Keep the actual mass in each reflection factor. -/
def carrierFactor (d : ℝ) (s : Bool) (k : ℝ) (j l : ℕ) :=
  wallAmplitude d s (firstWall s k) k^j*flightRate d s k^l/
    ((Real.sqrt 2:ℂ)*bandFrequency d k)

theorem frozen_transform (g : 𝓢(ℝ,ℂ)) (d : ℝ) (s : Bool) (k : ℝ) (j l : ℕ) (x : ℝ) :
    𝓕 (movingAmplitude g s k j l (d,0,0)) (-x)=carrierFactor d s k j l*g x := by
  have e := g.integrable.fourierInv_fourier_eq (𝓕 g).integrable (g.continuous.continuousAt (x:=x))
  rw [Real.fourierInv_eq'] at e
  rw [Real.fourier_real_eq_integral_exp_smul,←e,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have a : -2*π*u*(-x)=2*π*inner ℝ u x := by change -2*π*u*(-x)=2*π*(x*u); ring
  simp only [movingAmplitude,scaleAngle,carrierFactor,mul_zero,add_zero,zero_mul,
    flightChar,Complex.ofReal_zero,Complex.exp_zero,smul_eq_mul,a,SchwartzMap.fourier_coe]
  ring

variable (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (j l : ℕ)

include hg in
/-- Uniformity in the Fourier argument is essential because the sample
points move with the ray. Take a compact convex interval enclosing the
Fourier support to apply the mean value bound in the scale parameters. -/
theorem moving_transform_difference {a D T : ℝ} (ha : 0<a) :
    ∃ C : ℝ,0≤C ∧ ∀ v ∈ flightBox a D T,∀ w ∈ flightBox a D T,∀ x : ℝ,
      ‖𝓕 (movingAmplitude g s k j l v) x-𝓕 (movingAmplitude g s k j l w) x‖≤C*‖v-w‖ := by
  let f := movingAmplitude g s k j l
  let S := tsupport (fun u : ℝ => (𝓕 g) u)
  have hS : IsCompact S := hg
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall 0
  have b : Convex ℝ (flightBox a D T) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have c : ContDiffOn ℝ ∞ (Function.uncurry f) (flightBox a D T ×ˢ Metric.closedBall 0 R) :=
    fun z hz => (moving_amplitude_smooth g s k j l (ha.trans_le hz.1.1.1) z.2).contDiffWithinAt
  obtain ⟨L,hL⟩ := c.exists_lipschitzOnWith (by simp) (b.prod (convex_closedBall _ _))
    ((flight_box_compact _ _ _).prod (isCompact_closedBall _ _))
  refine ⟨(L:ℝ)*volume.real S,mul_nonneg L.coe_nonneg measureReal_nonneg,fun v hv w hw x => ?_⟩
  let e := fun u : ℝ => flightChar (-2*π*u*x)
  have ec : Continuous e := by unfold e flightChar; fun_prop
  have zero (z : FlightScale) (u : ℝ) (hu : u∉S) : f z u=0 := by
    by_contra h
    exact hu (moving_amplitude_support g s k j l z (subset_tsupport _ h))
  have hi (z : FlightScale) (hz : z ∈ flightBox a D T) : Integrable (fun u => e u*f z u) := by
    have cf : Continuous (f z) := continuous_iff_continuousAt.mpr fun u =>
      (moving_amplitude_smooth g s k j l (ha.trans_le hz.1.1) u).continuousAt.comp
        (f:=fun r => (z,r)) (continuousAt_const.prodMk continuousAt_id)
    apply (ec.mul cf).integrable_of_hasCompactSupport
    exact hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun u h => by by_contra hu; exact h (by simp [zero z u hu])) hS.isClosed)
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  change ‖(∫ u,e u*f v u)-(∫ u,e u*f w u)‖≤_
  rw [←integral_sub (hi v hv) (hi w hw),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S)
      (fun u hu => by simp [zero v u hu,zero w u hu]),mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
  intro u hu
  have h := hL.norm_sub_le (x:=(v,u)) ⟨hv,hR hu⟩ (y:=(w,u)) ⟨hw,hR hu⟩
  rw [←mul_sub,norm_mul,show ‖e u‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)] at h
  exact h

end
end SlabHeat3D
