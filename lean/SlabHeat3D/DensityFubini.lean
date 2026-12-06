import SlabHeat3D.SignedTailLimit
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {T : ℝ} {w : ℝ → ℂ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

/-- The fixed-board Fubini argument in (181) uses a finite sum of
separated time and frequency factors, together with the common phase. -/
structure DensitySection (T : ℝ) (w : ℝ → ℂ) (f : ℝ → ℝ → ℂ) : Prop where
  slices : ∀ t,Integrable (fun η => f η t)
  cont : Continuous (fun t => ∫ η,f η t)
  joint : Integrable (fun p : ℝ × ℝ => w p.2*f p.1 p.2)
    (volume.prod (volume.restrict (Icc (0:ℝ) T)))

theorem density_section_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℂ)
    (h : ∀ i ∈ s,DensitySection T w (f i)) :
    DensitySection T w (fun η t => ∑ i ∈ s,f i η t) := by
  constructor
  · exact fun t => integrable_finset_sum _ fun i hi => (h i hi).slices t
  · simp_rw [fun t => integral_finset_sum s (fun i hi => (h i hi).slices t)]
    exact continuous_finset_sum s fun i hi => (h i hi).cont
  · simp only [mul_sum]
    exact integrable_finset_sum _ fun i hi => (h i hi).joint

theorem density_section_phase (N : ℝ) {a g : ℝ → ℂ}
    (hw : MemLp w 2 μ₀) (ha : Continuous a) (ig : Integrable g) :
    DensitySection T w (fun η t => a t*(portPhase (η/N) t*g η)) := by
  constructor
  · exact fun t => (phase_integrable ig N t).const_mul _
  · simp only [integral_const_mul]
    apply ha.mul
    apply continuous_of_dominated (bound:=fun η => ‖g η‖)
      (fun t => (phase_integrable ig N t).aestronglyMeasurable) _ ig.norm
    · exact ae_of_all _ fun η => (phase_cont _).mul continuous_const
    · exact fun t => ae_of_all _ fun η => by rw [norm_mul,port_phase_unit,one_mul]
  · have i := (weighted_cont_mem hw ha).integrable (by norm_num)
    have c : Continuous (fun p : ℝ × ℝ => portPhase (p.1/N) p.2) := by
      unfold portPhase; fun_prop
    have x := ig.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=μ₀))
    have y := i.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)))
    simp only [show ∀ η t,w t*(a t*(portPhase (η/N) t*g η))=
      (w t*a t)*(portPhase (η/N) t*g η) from fun _ _ => (mul_assoc _ _ _).symm]
    refine (ig.norm.mul_prod i.norm).mono' (y.mul (c.aestronglyMeasurable.mul x)) ?_
    filter_upwards with p
    change ‖w p.2*a p.2*(portPhase (p.1/N) p.2*g p.1)‖≤‖g p.1‖*‖w p.2*a p.2‖
    rw [norm_mul,norm_mul (portPhase _ _),port_phase_unit,one_mul,mul_comm]

end
end SlabHeat3D
