import SlabHeat3D.DrivenBathFormula
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

private theorem spatial_mean (f : H) : (∫ x,‖f x‖ ∂ρ)≤‖f‖ := by
  have c := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ρ) Real.HolderConjugate.two_two
    (f:=fun _ => 1) (g:=fun x => ‖f x‖) (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun _ => norm_nonneg _) (memLp_const 1) (by simpa using (Lp.memLp f).norm)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,←ray_section_square f (EventuallyEq.refl _ _),
    Real.sqrt_sq (norm_nonneg _)] at c
  simpa using c

private def spatialIntegral (E : Set PacketPoint) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in E,f x ∂ρ
      map_add' := fun f g => by
        rw [←integral_add ((Lp.memLp f).integrable (by norm_num)).integrableOn
          ((Lp.memLp g).integrable (by norm_num)).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun z f => by
        refine Eq.trans ?_ (integral_smul (μ:=Measure.restrict ρ E) z (⇑f))
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul z f)) }
    1 (fun f => by
      rw [one_mul]
      refine (norm_integral_le_integral_norm (μ:=Measure.restrict ρ E) (⇑f)).trans ?_
      exact (setIntegral_le_integral ((Lp.memLp f).integrable (by norm_num)).norm
        (ae_of_all _ fun _ => norm_nonneg _)).trans (spatial_mean f))

/-- Read the same time integral in the bulk L² space and on individual
characteristics. Only almost-everywhere equality of the sections is used. -/
theorem bulk_ray_integral {A : ℝ → H} (i : Integrable A W(T))
    {G : ℝ × PacketPoint → ℂ} (m : Measurable G)
    (e : ∀ᵐ b ∂W(T),⇑(A b) =ᵐ[ρ] fun x => G (b,x)) :
    Integrable G (Measure.prod W(T) ρ) ∧
    ⇑(∫ b in Ioc 0 T,A b) =ᵐ[ρ] fun x => ∫ b in Ioc 0 T,G (b,x) := by
  have j : Integrable G (Measure.prod W(T) ρ) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨e.mono fun b h => ((Lp.memLp (A b)).integrable (by norm_num)).congr h,?_⟩
    apply i.norm.mono' (m.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
    filter_upwards [e] with b h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (spatial_mean (A b))
    exact integral_congr_ae (h.mono fun _ u => congrArg norm u.symm)
  refine ⟨j,?_⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((Lp.memLp (∫ b in Ioc 0 T,A b)).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => j.integral_prod_right.integrableOn)
  intro E _ _
  have k := j.integrableOn (s:=univ ×ˢ E)
  rw [IntegrableOn,←Measure.prod_restrict,Measure.restrict_univ] at k
  refine ((spatialIntegral E).integral_comp_comm i).symm.trans (Eq.trans ?_
    (integral_integral_swap (f:=fun b x => G (b,x)) k))
  apply integral_congr_ae
  filter_upwards [e] with b h
  exact integral_congr_ae (ae_restrict_of_ae h)

end
end SlabHeat3D
