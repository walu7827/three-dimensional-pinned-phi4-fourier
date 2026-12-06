import SlabHeat3D.ReturnShortIntegral
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology SchwartzMap
set_option maxHeartbeats 800000

/-- R13 (115). Fix the short time first and then take the board limit.
Only the fourth-input integral is cut. The physical source retains its full clock. -/
theorem face_short_return {ν ℓ α δ L : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (ha : 0<α) (hd : 0<δ) (hL : δ≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0<r → ∀ᶠ cutoff : ℝ in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let b := faceAngularDensity n (α*ε n^2) δ L
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs)
          (L*n) (η/n) (fourthWick U (faceHessian U (η/n))))
        (fourthWick U (fullReturnHessian U (faceHessian U (η/n)) (L*n) (η/n)))) ∧
      ShortReturnApprox U ν (ε n) L cutoff (fun η => faceHessian U (η/n)) b r := by
  intro r rp
  have l := hd.le.trans hL
  obtain ⟨E,D,e,_,d,w⟩ := return_crossing_window hν l hr (by norm_num : (0:ℝ)≤1/2)
  obtain ⟨C,cp,b⟩ := face_density_sequence ha hd hL ε scale
  let v := fun η : ℝ => C*(1+‖η‖)^(-((3:ℕ):ℝ))
  have iv : Integrable v :=
    (integrable_one_add_norm (by norm_num) :
      Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C
  filter_upwards [return_tail_small ν L D (∫ η,v η) (half_pos rp)] with cutoff p
  filter_upwards [face_fourth_reduction hν hl ha hd hL ε m he scale _ (half_pos rp),
    aspect,(flight_coupling_limits he scale).1.eventually_lt_const e,eventually_gt_atTop 0]
    with n a size small hn
  obtain ⟨hs,a⟩ := a
  refine ⟨hs,?_⟩
  intro U density
  refine ⟨a.1,short_return_integral hν (he n) hs hn l d p.1 ?_ ?_ (b n).1 ?_ p.2 a.2.1 a.2.2⟩
  · intro i j
    have eq : faceTimeHessian U=transportedHessian U faceInitial :=
      (funext (transport_face U)).symm
    simp_rw [←integrated_face,eq]
    exact return_matrix_measurable _ _ (transport_cont U faceInitial) i j
  · exact fun η => w n (m n) size (ε n) (he n) small.le hs _
      (face_hessian_bound hν zero_le_one (he n) hs (η/n))
  · refine integral_mono (b n).1.norm iv (fun η => ((b n).2.2 η).trans_eq ?_)
    unfold v
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,div_eq_mul_inv]

end
end SlabHeat3D
