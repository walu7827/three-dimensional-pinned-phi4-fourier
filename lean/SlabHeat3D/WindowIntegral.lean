import SlabHeat3D.WindowShift
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem window_norm_integral (f : ParityTimeSpace T) :
    (∫ t in Ioc 0 T,‖f t‖) ≤ Real.sqrt (volume.real (Ioc 0 T))*‖f‖ := by
  have c := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=W(T)) Real.HolderConjugate.two_two
    (f:=fun _ => 1) (g:=fun t => ‖f t‖) (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun _ => norm_nonneg _) (memLp_const 1) (by simpa using (Lp.memLp f).norm)
  simpa only [one_mul,Real.rpow_two,←Real.sqrt_eq_rpow,←window_square,Real.sqrt_sq (norm_nonneg _),
    one_pow,setIntegral_const,smul_eq_mul,mul_one] using c

/-- Read a time integral from an L² class. Used to identify both Volterra
integrals almost everywhere without evaluating a class at a fixed time. -/
def windowIntegral (T : ℝ) (E : Set ℝ) : ParityTimeSpace T →L[ℂ] slabParity :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in E,f t ∂W(T)
      map_add' := fun f g => by
        rw [←integral_add ((Lp.memLp f).integrable (by norm_num)).integrableOn
          ((Lp.memLp g).integrable (by norm_num)).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun z f => by
        refine Eq.trans ?_ (integral_smul (μ:=Measure.restrict W(T) E) z (⇑f))
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul z f)) }
    (Real.sqrt (volume.real (Ioc 0 T))) (fun f => by
      refine (norm_integral_le_integral_norm (μ:=Measure.restrict W(T) E) (⇑f)).trans ?_
      exact (setIntegral_le_integral ((Lp.memLp f).integrable (by norm_num)).norm
        (ae_of_all _ fun _ => norm_nonneg _)).trans (window_norm_integral f))

end
end SlabHeat3D
