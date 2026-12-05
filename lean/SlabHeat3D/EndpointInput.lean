import SlabHeat3D.ReflectedTranslationHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

variable {ν B X k : ℝ} (hν : 0<ν) (hx : X ∈ Ioo (0:ℝ) 1)
    (hk : Real.sin k≠0) (y z : WaveCircle) (s : Bool)
local notation "D" => limitingNormalMass ν y z

include hν hk hx
/-- A common time majorant, independent of the degree of the input.
Only interior bounds enter, since each ray hits the wall at countably many times. -/
theorem endpoint_phase_bound (η B : ℝ) {F : PacketPoint → ℂ} {C : ℝ}
    (b : ∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 → ‖F x‖≤C) :
    ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),
      ‖portPhase η a*endpointSignal ν F X k y z s a‖≤C := by
  have hd := limit_mass_positive hν y z
  filter_upwards [endpoint_gap_ae hd hk hx s B] with a h
  have e := ray_position_interior h
  have r := wall_reflectivity_nonneg D k
  unfold endpointSignal
  dsimp only
  rw [norm_mul,port_phase_unit,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg r _)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r (wall_reflectivity_lt_one hd hk).le)).trans
  unfold branchAmplitude
  split <;> exact b _ e

theorem endpoint_integral_bound (η : ℝ) (hb : 0≤B) {F : PacketPoint → ℂ} {C : ℝ}
    (b : ∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 → ‖F x‖≤C) :
    ‖endpointFourier ν B η F X k y z s‖≤B*C := by
  refine (norm_integral_le_of_norm_le (integrable_const C)
    (endpoint_phase_bound hν hx hk y z s η B b)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul]

theorem endpoint_input_limit (B η : ℝ) {F : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (c : ∀ n,Continuous (F n)) {C : ℝ} (b : ∀ n x,‖F n x‖≤C)
    (l : ∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 → Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => endpointFourier ν B η (F n) X k y z s) atTop
      (𝓝 (endpointFourier ν B η f X k y z s)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C) _
    (integrable_const _) (fun n => endpoint_phase_bound hν hx hk y z s η B (fun x _ => b n x))
  · filter_upwards [endpoint_gap_ae (limit_mass_positive hν y z) hk hx s B] with a h
    have e := ray_position_interior h
    simp only [endpointSignal]
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    unfold branchAmplitude
    split <;> exact l _ e
  · exact fun n => ((phase_cont η).measurable.mul
      (endpoint_signal_measurable (c n) _ _ _ _ _ _)).aestronglyMeasurable

end
end SlabHeat3D
