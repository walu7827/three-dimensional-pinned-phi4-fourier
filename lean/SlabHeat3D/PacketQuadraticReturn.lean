import SlabHeat3D.ReturnAverage
import SlabHeat3D.WeakSourceFrequency
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff

open scoped SchwartzMap

/-- R13 (115), first bullet, F_g. This holds for every Schwartz
weight, in particular the very same beta_psi as in (112). -/
theorem packet_quadratic_return_tail {ν ℓ B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hb : 0≤B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      let a := returnContribution U ν (ε n) B (fun η => bulkHessian U Q B (η/n)) β
      Integrable a ∧ (∫ η,‖a η‖)<r := by
  intro r hr
  obtain ⟨A,a⟩ := packet_symbol_bounded c
  let K := B*|A| *(1/ν)+(2+B)*(|A| *(1/ν)*(1/ν))
  have hk : 0≤K := by unfold K; positivity
  have iw : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  filter_upwards [force_positive_scale hν hl ε he scale,eventually_gt_atTop 0,wrapped_unit g hg,
    return_average_tail hν hb hk iw (fun η => by positivity) hr] with n p hn u s
  refine ⟨p.2,?_⟩
  intro U Q v
  have sym : ∀ i j,Q i j=Q j i := packet_odd_symmetric _
  exact return_average hν (he n) p.2 hn hb hk
    (fun η => bulk_hessian_symmetric sym U B (η/n))
    (return_matrix_measurable _ _ (bulk_time_cont U Q))
    (force_packet_bound hν (he n) p.2 hb (abs_nonneg A) u c
      (fun x hx => (a x hx).trans (le_abs_self _)) hn)
    β.integrable (fun _ => le_rfl) s.1 s.2

end
end SlabHeat3D
