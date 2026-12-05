import SlabHeat3D.ReturnAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff

/-- R13 (115), first bullet, F_partial. The entire quadratic-input
contribution vanishes in absolute frequency integral, with b_n and S_eta. -/
theorem face_quadratic_return_tail {ν ℓ α δ L : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (ha : 0<α) (hd : 0<δ) (hL : δ≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let b := faceAngularDensity n (α*ε n^2) δ L
      let f := returnContribution U ν (ε n) L (fun η => faceHessian U (η/n)) b
      Integrable f ∧ (∫ η,‖f η‖)<r := by
  intro r hr
  obtain ⟨D,hD,h⟩ := face_density_sequence ha hd hL ε scale
  let w := fun x : ℝ => D*(1+‖x‖)^(-((2:ℕ):ℝ))
  have iw : Integrable w :=
    (integrable_one_add_norm (by norm_num) : Integrable (fun x : ℝ => (1+‖x‖)^(-((2:ℕ):ℝ)))).const_mul D
  have bw (n : ℕ) (η : ℝ) : ‖faceAngularDensity n (α*ε n^2) δ L η‖*(1+|η|)≤w η := by
    refine (mul_le_mul_of_nonneg_right ((h n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    unfold w
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp
  let K := 1/2*(1/ν)+1/(2*ν^2)
  have hk : 0≤K := by unfold K; positivity
  have l := hd.le.trans hL
  filter_upwards [force_positive_scale hν hl ε he scale,eventually_gt_atTop 0,
    return_average_tail hν l hk iw (fun η => by unfold w; positivity) hr] with n p hn s
  refine ⟨p.2,?_⟩
  intro U b f
  apply return_average hν (he n) p.2 hn l hk (fun η => face_hessian_symmetric U (η/n))
    _ _ (h n).1 (bw n) s.1 s.2
  · intro a b
    have a₀ : faceTimeHessian U=transportedHessian U faceInitial :=
      (funext (transport_face U)).symm
    simp_rw [←integrated_face,a₀]
    exact return_matrix_measurable _ _ (transport_cont U faceInitial) a b
  · intro η i
    refine (force_face_bound hν (he n) p.2 η i).trans (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))) hk)
    linarith

end
end SlabHeat3D
