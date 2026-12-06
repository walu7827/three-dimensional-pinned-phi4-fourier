import SlabHeat3D.ExitClock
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

private theorem turn_twice (j : ℕ) (w : SlabWave) : exitWave j (exitWave j w)=w := by
  rcases neg_one_pow_eq_or ℝ j with e|e <;>
    simp [exitWave,e,normal_angle_coe]

/-- Integrate the single-flight change over the normalized wave law.
The norm identity is needed to sum all reflected contributions. -/
theorem exit_integral_change (p : 0<ν) (hl : 0<ℓ) (j : ℕ)
    {A : ℝ × SlabWave → ℂ} {D : PacketPoint → ℂ}
    (m : StronglyMeasurable A) (i : Integrable D ρ)
    (e : ∀ w : SlabWave,Real.sin (normalAngle w.1)≠0 → ∀ᵐ x ∂volume,
      (Ioc 0 T).indicator (fun r => A (r,exitWave j w))
        (ℓ*((firstSpan (exitSide w) x+j)/exitSpeed ν w))=
      exitSpeed ν w • (Ico 0 1).indicator (fun X => D (X,w)) x) :
    Integrable A (Measure.prod W(T) waveLaw) ∧
    (∫ q,A q ∂Measure.prod W(T) waveLaw)=ℓ • ∫ x,D x ∂ρ ∧
    (∫ q,‖A q‖ ∂Measure.prod W(T) waveLaw)=ℓ*(∫ x,‖D x‖ ∂ρ) := by
  have a : ∀ᵐ w ∂waveLaw,
      Integrable (fun r => A (r,exitWave j w)) W(T) ∧
      (∫ r in Ioc 0 T,A (r,exitWave j w))=ℓ • ∫ X,D (X,w) ∂cellLaw ∧
      (∫ r in Ioc 0 T,‖A (r,exitWave j w)‖)=ℓ • ∫ X,‖D (X,w)‖ ∂cellLaw := by
    filter_upwards [exit_wave_regular,i.prod_left_ae] with w hk h
    have v : 0<exitSpeed ν w := normal_travel_pos (limit_mass_positive p _ _) hk
    have c : StronglyMeasurable (fun r => A (r,exitWave j w)) :=
      m.comp_measurable (measurable_id.prodMk measurable_const)
    have b := exit_clock_change hl v (exitSide w) j c h (e w hk)
    refine ⟨b.1,b.2,(exit_clock_change hl v (exitSide w) j c.norm h.norm ?_).2⟩
    filter_upwards [e w hk] with X t
    have u := congrArg norm t
    simpa only [norm_indicator_eq_indicator_norm,norm_smul,Real.norm_eq_abs,abs_of_pos v,
      smul_eq_mul] using u
  have law := exit_wave_law j
  have n := (m.norm.integral_prod_left' (μ:=W(T))).aestronglyMeasurable (μ:=waveLaw)
  have b : Integrable A (Measure.prod W(T) waveLaw) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    refine ⟨?_,(law.integrable_comp n).mp ((i.norm.integral_prod_right.smul ℓ).congr ?_)⟩
    · filter_upwards [law.quasiMeasurePreserving.ae a] with w h
      simpa only [turn_twice] using h.1
    · exact a.mono fun _ h => h.2.2.symm
  refine ⟨b,?_,?_⟩
  · rw [integral_prod_symm _ b,integral_prod_symm _ i,←integral_smul]
    exact (law.hasLaw.integral_comp b.integral_prod_right.aestronglyMeasurable).symm.trans
      (integral_congr_ae (a.mono fun _ h => h.2.1))
  · rw [integral_prod_symm _ b.norm,integral_prod_symm _ i.norm,←integral_const_mul]
    exact (law.hasLaw.integral_comp n).symm.trans (integral_congr_ae (a.mono fun _ h => h.2.2))

end
end SlabHeat3D
