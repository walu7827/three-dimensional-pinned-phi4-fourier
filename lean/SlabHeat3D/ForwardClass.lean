import SlabHeat3D.ForwardRay
import SlabHeat3D.RaySections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

theorem forward_ray_bound (p : 0<ν) (g : C(PacketPoint,ℂ)) :
    ∃ C : ℝ,∀ x ∈ bulkRegular,∀ a : ℝ,0≤a → ‖forwardRay ν g a x‖≤C := by
  obtain ⟨C,b⟩ := packet_symbol_bounded g.continuous
  refine ⟨C,?_⟩
  rintro ⟨X,w,y,z⟩ hx a ha
  let k := normalAngle w
  have hk : Real.sin k≠0 := by
    have t := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at t
    have v : (fourier 1 (k:WaveCircle)).im≠0 := by
      rw [show (k:WaveCircle)=w from normal_angle_coe _]
      exact hx.2
    rwa [t,Complex.exp_ofReal_mul_I_im] at v
  let d := limitingNormalMass ν y z
  let j := endpointLeg d X true k a
  have hd := limit_mass_positive p y z
  have h : (rayEndpoint d X a true k j y z).1 ∈ Icc (0:ℝ) 1 := by
    have e := endpoint_gap hd hk hx.1 true ha
    change firstSpan _ (rayGap d X a true k j) ∈ _
    change rayGap d X a true k j ∈ Ioc (0:ℝ) 1 at e
    unfold firstSpan
    split
    · exact ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1.le⟩
    · exact ⟨e.1.le,e.2⟩
  change ‖((wallReflectivity d k ^ j : ℝ):ℂ)*g (rayEndpoint d X a true k j y z)‖≤C
  have r := wall_reflectivity_nonneg d k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg r _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r
    (wall_reflectivity_lt_one hd hk).le)).trans (b _ h)

theorem forward_ray_mem (p : 0<ν) (g : C(PacketPoint,ℂ)) {a : ℝ} (ha : 0≤a) :
    MemLp (forwardRay ν g a) 2 μ := by
  obtain ⟨C,h⟩ := forward_ray_bound p g
  exact MemLp.of_bound ((forward_ray_meas ν g).of_uncurry_left.aestronglyMeasurable) C
    (frequency_regular.mono fun x hx => h x hx a ha)

theorem forward_ray_joint (p : 0<ν) (B : ℝ) (g : C(PacketPoint,ℂ)) :
    MemLp (Function.uncurry (forwardRay ν g)) 2 ((volume.restrict (Ioc 0 B)).prod μ) := by
  obtain ⟨C,h⟩ := forward_ray_bound p g
  refine MemLp.of_bound (forward_ray_meas ν g).aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae frequency_regular] with q t v
  exact h q.2 v q.1 t.1.le

def forwardClass (ν : ℝ) (g : C(PacketPoint,ℂ)) : ℝ → H :=
  raySection μ (Function.uncurry (forwardRay ν g))

theorem forward_class_ae (p : 0<ν) (g : C(PacketPoint,ℂ)) {a : ℝ} (ha : 0≤a) :
    ⇑(forwardClass ν g a) =ᵐ[μ] forwardRay ν g a := by
  have m := forward_ray_mem p g ha
  unfold forwardClass raySection
  simp only [Function.uncurry,dif_pos m]
  exact m.coeFn_toLp

theorem forward_class_integrable (p : 0<ν) (B : ℝ) (g : C(PacketPoint,ℂ)) :
    IntegrableOn (forwardClass ν g) (Ioc 0 B) :=
  (ray_section_mem (forward_ray_joint p B g)).integrable (by norm_num)

end
end SlabHeat3D
