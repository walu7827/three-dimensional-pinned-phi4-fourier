import SlabHeat3D.FaceTailClock
import SlabHeat3D.ForwardHistory
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

def facePhaseField (ν ℓ : ℝ) (q : ℝ × PacketPoint) :=
  faceImpactSymbol ν ℓ q.1 ℓ q.2 true

theorem face_phase_meas (p : 0<ν) (ℓ : ℝ) : Measurable (facePhaseField ν ℓ) := by
  have m : Measurable (Function.uncurry
      (fun q : ℝ × PacketPoint => portPhase (q.1/ℓ))) := by
    unfold Function.uncurry portPhase
    fun_prop
  have t := face_read_measurable p ℓ measurable_snd.fst measurable_snd.snd true m
    (fun _ _ => (port_phase_unit _ _).le)
  simpa only [face_read_phase] using t

theorem face_phase_mem (p : 0<ν) (ℓ η : ℝ) :
    MemLp (fun x => faceImpactSymbol ν ℓ η ℓ x true) 2 μ :=
  MemLp.of_bound ((face_phase_meas p ℓ).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (1/2)
    (ae_of_all _ fun _ => face_impact_bound p ..)

theorem shifted_density_mem (n : ℕ) (hz : 0≤z) (hd : 0<δ) (hB : δ≤B) (ℓ b : ℝ) :
    Integrable (fun η => faceAngularDensity n z δ B η*portPhase (η/ℓ) b) := by
  have c : Continuous (fun η => portPhase (η/ℓ) b) := by unfold portPhase; fun_prop
  have i := face_angular_integrable n hz hd hB
  apply i.norm.mono' (i.aestronglyMeasurable.mul c.aestronglyMeasurable)
  exact ae_of_all _ fun η => by rw [Pi.mul_apply,norm_mul,port_phase_unit,mul_one]

/-- Apply (88) at the sum of the impact and response times.
Normal reversal turns the backward cumulative formula into the forward one. -/
theorem face_shift_read (p : 0<ν) (hl : 0<ℓ) (n : ℕ) (hz : 0≤z) (hd : 0<δ) (hB : δ≤B)
    {b : ℝ} (hb : 0≤b) {x : PacketPoint} (hx : x.1 ∈ Icc (0:ℝ) 1) :
    (∫ η,faceAngularDensity n z δ B η*portPhase (η/ℓ) b*facePhaseField ν ℓ (η,x))=
      ∫ r in Ioc 0 (ℓ*B),faceTail ℓ (z*n) δ B (r+b)*forwardHistory ν ℓ (r,x) := by
  have t := source_hit_integral (B:=B) p hl hx (reflectNormal x.2)
    (shifted_density_mem n hz hd hB ℓ b) (face_tail_integrable ℓ (z*n) δ B b (ℓ*B))
  have e : ∀ a : ℝ,0≤a →
      (∫ η,faceAngularDensity n z δ B η*portPhase (η/ℓ) b*portPhase η a)=
      ∫ r in Ioc 0 (ℓ*B),faceTail ℓ (z*n) δ B (r+b)*hitBy (ℓ*a) r := by
    intro a ha
    have u (η : ℝ) : portPhase (η/ℓ) b=portPhase η (b/ℓ) := by
      unfold portPhase
      rw [div_mul_eq_mul_div,mul_div_assoc]
    simp_rw [mul_assoc,u,←source_phase_sum]
    rw [face_angular_inversion n hz hd hB _ (add_nonneg (div_nonneg hb hl.le) ha),
      face_tail_clock hl n z hB ha hb]
  have v := t e
  simp only [face_read_reverse] at v
  simp only [face_read_phase] at v
  exact v

end
end SlabHeat3D
