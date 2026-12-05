import SlabHeat3D.PositionAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
private theorem shifted_power {r : ℝ} (h : r< -1) :
    Integrable (fun u : ℝ => (1+u)^r) (volume.restrict (Ioi (0:ℝ))) := by
  have a := ((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage
    (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
      (integrableOn_Ioi_rpow_of_lt h zero_lt_one)
  have e : (fun x : ℝ => 1+x) ⁻¹' Set.Ioi 1=Set.Ioi 0 := by ext x; simp
  rw [e] at a
  exact a

theorem averaged_time_integrable {ν ℓ : ℝ} (p : 0<ν) (h : 0≤ℓ) (l q : ℝ) :
    Integrable (averagedFour ν ℓ l q) (volume.restrict (Ioi (0:ℝ))) := by
  obtain ⟨C,_,b⟩ := averaged_four_decay p
  have a := ((shifted_power (by norm_num : (-(7/6):ℝ)< -1)).add
    (shifted_power (by norm_num : (-(7/3):ℝ)< -1))).const_mul C
  apply a.mono' (averaged_four_cont p ℓ l q).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
  exact b ℓ h l q u hu.le

/-- Remove the damping only on the already position-averaged time
integral. No individual sign or wave slice needs an integrable time tail. -/
theorem remove_time_damping {f : ℝ → ℂ} (a : Integrable f (volume.restrict (Ioi (0:ℝ)))) :
    Tendsto (fun η : ℝ => ∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*f u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0:ℝ),f u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖) ?_ ?_ a.norm ?_
  · exact Eventually.of_forall fun η =>
      (show Continuous (fun u : ℝ => (Real.exp (-η*u):ℂ)) by fun_prop).aestronglyMeasurable.mul
        a.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hη)) hu.le))
  · filter_upwards with u
    have c : Continuous (fun η : ℝ => (Real.exp (-η*u):ℂ)*f u) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

end
end SlabHeat3D
