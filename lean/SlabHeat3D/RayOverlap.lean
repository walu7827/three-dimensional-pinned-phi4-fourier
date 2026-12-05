import SlabHeat3D.RayHistoryRead
import SlabHeat3D.ImpactExchange
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem ray_atom {d k X ℓ t : ℝ} (s : Bool) (r : ℝ → ℝ)
    (m : Measurable r) (i : ℕ) :
    let a := hitMass d k s i
    let D := ℓ*impactTime d X s k i
    Measurable (fun l => a*portPhase (l/t) D) ∧
    Measurable (fun x => a*hitBy D (r x)) ∧
    (∀ l,‖a*portPhase (l/t) D‖≤‖a‖) ∧
    (∀ x,‖a*hitBy D (r x)‖≤‖a‖) := by
  intro a D
  refine ⟨?_,measurable_const.mul (hit_by_measurable.comp (measurable_const.prodMk m)),?_,?_⟩
  · unfold portPhase
    fun_prop
  · intro l
    rw [norm_mul,port_phase_unit,mul_one]
  · intro x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hit_by_bound _ _)

/-- Integrate both full signed histories, allowing distinct wave
vectors and therefore different reflection factors in the two slots. -/
theorem ray_overlap {d k e h X ℓ t : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (he : 0<e) (hh : Real.sin h≠0) (hx : X ∈ Set.Icc (0:ℝ) 1) (hl : 0≤ℓ) (ht : 0<t) :
    (∫ l,rayRead d X ℓ k true (portPhase (l/t))*rayRead e X ℓ h false (portPhase (l/t))
      ∂recordFrequency 1)=
    (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,rayRead d X ℓ k true (fun u => hitBy u (t-r))*
      rayRead e X ℓ h false (fun u => hitBy u r)) := by
  exact exchange_clock_pair (hit_mass_sum hd hk true).summable (hit_mass_sum he hh false).summable
    (ray_atom (X := X) (ℓ := ℓ) (t := t) true (fun r => t-r) (measurable_const.sub measurable_id))
    (ray_atom (X := X) (ℓ := ℓ) (t := t) false id measurable_id)
    (fun i j => weighted_clock_pair (impact_overlap ht
      (hit_duration_nonneg hd hk hx hl true i) (hit_duration_nonneg he hh hx hl false j)) _ _)

end
end SlabHeat3D
