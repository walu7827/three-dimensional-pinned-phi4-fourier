import SlabHeat3D.FixedLegDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "pairLaw" => waveLaw.prod waveLaw

/-- Restore the Poisson normalization only after the half-line cosine transform. -/
theorem fixed_width_bound {ν : ℝ} (p : 0<ν) :
    ∃ K : ℝ,0≤K ∧ ∀ η : ℝ,0<η → ∀ a : SlabWave,
      (∫ z,poissonWidth η (collisionPhase ν (a,z)) ∂pairLaw)≤K := by
  obtain ⟨C,_,b⟩ := fixed_cosine_decay p
  let M := fun u : ℝ => C*(1+u)^(-(7/6:ℝ))
  have m : Integrable M (volume.restrict (Ioi (0:ℝ))) := by
    have v := ((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage
      (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7/6:ℝ)< -1) zero_lt_one)
    rw [show (fun x : ℝ => 1+x) ⁻¹' Set.Ioi 1=Set.Ioi 0 by ext; simp] at v
    exact Integrable.const_mul v C
  refine ⟨π⁻¹*|∫ u in Ioi (0:ℝ),M u|,by positivity,fun η h a => ?_⟩
  let φ := fun z => collisionPhase ν (a,z)
  have c : Continuous φ := (phase_four_cont ν).comp (continuous_const.prodMk continuous_id)
  have t := damped_average_eq (integrable_const (μ:=pairLaw) (1:ℂ)) c h
  simp only [mul_one] at t
  have e (x) : poissonWidth η x=π⁻¹*resonanceKernel η x := by
    unfold poissonWidth resonanceKernel
    rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (le_abs_self _).trans (le_trans ?_ (le_abs_self _))
  rw [←Real.norm_eq_abs,←Complex.norm_real,←integral_complex_ofReal,←t]
  apply norm_integral_le_of_norm_le m
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) hu.le))).trans (b a u hu.le)

end
end SlabHeat3D
