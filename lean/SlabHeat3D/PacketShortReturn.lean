import SlabHeat3D.ReturnShortIntegral
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology SchwartzMap
set_option maxHeartbeats 800000

/-- R13 (115). Fix the short time first and then take the board limit.
Only the fourth-input integral is cut. The physical source retains its full clock. -/
theorem packet_short_return {ν ℓ B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hb : 0≤B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0<r → ∀ᶠ cutoff : ℝ in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs)
          (B*n) (η/n) (fourthWick U (bulkHessian U Q B (η/n))))
        (fourthWick U (fullReturnHessian U (bulkHessian U Q B (η/n)) (B*n) (η/n)))) ∧
      ShortReturnApprox U ν (ε n) B cutoff (fun η => bulkHessian U Q B (η/n)) β r := by
  intro r rp
  obtain ⟨K,k⟩ := packet_symbol_bounded c
  have p := mul_nonneg hb (abs_nonneg K)
  obtain ⟨E,D,e,_,d,w⟩ := return_crossing_window hν hb hr p
  filter_upwards [return_tail_small ν B D (∫ η,‖β η‖) (half_pos rp)] with cutoff q
  filter_upwards [packet_fourth_reduction hν hl hb ε m he scale g hg c β _ (half_pos rp),
    aspect,(flight_coupling_limits he scale).1.eventually_lt_const e,eventually_gt_atTop 0,
    wrapped_unit g hg] with n a size small hn unit
  obtain ⟨hs,a⟩ := a
  refine ⟨hs,?_⟩
  intro U Q
  refine ⟨a.1,short_return_integral hν (he n) hs hn hb d q.1
    (return_matrix_measurable _ _ (bulk_time_cont U Q)) ?_ β.integrable le_rfl q.2 a.2.1 a.2.2⟩
  intro η
  apply w n (m n) size (ε n) (he n) small.le hs
  exact bulk_hessian_bound hν zero_le_one (he n) hn hs hb (abs_nonneg K)
    (packet_hessian_bound unit c (abs_nonneg K) (fun x hx => (k x hx).trans (le_abs_self K))) (η/n)

end
end SlabHeat3D
