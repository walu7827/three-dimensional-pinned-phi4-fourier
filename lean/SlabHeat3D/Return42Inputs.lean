import SlabHeat3D.Return42Frequency
import SlabHeat3D.Return42Removal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {ν ℓ L A : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤e n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
  (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
local notation "W" => fun n (s : 3*e n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s

open scoped SchwartzMap

include scale in
/-- On every sufficiently large board, simultaneously for all frequencies,
(122) is exactly the change in the original high return (119) when only
the fourth input is kept. The value assigned outside the Hartree range
therefore never enters either limit. -/
theorem eventually_remove42 (hl : 0≤L) (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
      SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ) :
    ∀ᶠ n in atTop,∃ s : 3*e n<ν^4,
      let V := W n s
      let c := hartreeProfile n (m n) p zero_le_one (he n) s
      ∀ η,(∀ i j,F n V η i j=F n V η j i) →
        board42 p he L F n η=
          projectedSourceRead V c ν (e n) (L*n) (η/n) (F n V η)-
          sourceRead ν 1 (e n) (L*n) (η/n) (fromFourth V c (F n V η) (L*n) (η/n)) := by
  have small := (flight_coupling_limits he scale).1.const_mul 3
  rw [mul_zero] at small
  filter_upwards [small.eventually_lt_const (by positivity : 0<ν^4),eventually_gt_atTop 0]
    with n s hn
  refine ⟨s,?_⟩
  intro V c η sym
  rw [board42,dif_pos s]
  exact (projected_remove42 p (he n) s sym hn (by positivity) _).symm

include scale ha aspect

/-- R14 (122), F_partial. The time integral uses η/n. Its absolute
frequency integral vanishes with the actual moving density from (88). -/
theorem r14_122_face {α δ : ℝ} (hp : 0<α) (hd : 0<δ) (hl : δ≤L) :
    Vanishes42 (board42 (m:=m) p he L (fun n V η => faceHessian V (η/n)))
      (fun n => faceAngularDensity n (α*e n^2) δ L) := by
  obtain ⟨D,_,b⟩ := face_density_sequence hp hd hl e scale
  let w := fun η : ℝ => D*(1+‖η‖)^(-((2:ℕ):ℝ))
  have iw : Integrable w :=
    (integrable_one_add_norm (by norm_num) :
      Integrable (fun η : ℝ => (1+‖η‖)^(-((2:ℕ):ℝ)))).const_mul D
  have bw (n : ℕ) (η : ℝ) : ‖faceAngularDensity n (α*e n^2) δ L η‖*(1+|η|)≤w η := by
    refine (mul_le_mul_of_nonneg_right ((b n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    unfold w
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp
  let K := 1/2*(1/ν)+1/(2*ν^2)
  have hk : 0≤K := by unfold K; positivity
  refine r14_122 p he scale ha aspect (hd.le.trans hl) _ hk
    (fun n η => min 1 (|η|/n)) ?_ ?_ (fun n => (b n).1) iw bw
  · intro n η
    exact ⟨le_min zero_le_one (by positivity),(min_le_right _ _).trans
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩
  · filter_upwards with n
    intro s V Z
    refine ⟨?_,fun η => ⟨face_hessian_symmetric V _,face_hessian_mirror p (he n) s _,
      force_face_bound p (he n) s η⟩⟩
    intro a b
    change Measurable (fun η : ℝ => faceHessian V (η/n) a b)
    have z : faceTimeHessian V=transportedHessian V faceInitial := (funext (transport_face V)).symm
    simp_rw [←integrated_face,z]
    exact return_matrix_measurable _ _ (transport_cont V faceInitial) a b

/-- R14 (122), F_g. The original wrapped window and packet Hessian
are retained. The weight can be the same β_ψ already chosen in (112). -/
theorem r14_122_packet (hl : 0≤L) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {f : PacketPoint → ℂ} (c : Continuous f) (β : 𝓢(ℝ,ℂ)) :
    Vanishes42 (board42 (m:=m) p he L (fun n V η =>
      bulkHessian V (packetHessian (wrappedWindow g n) f) L (η/n))) (fun _ => β) := by
  obtain ⟨D,d⟩ := packet_symbol_bounded c
  let K := L*|D| *(1/ν)+(2+L)*(|D| *(1/ν)*(1/ν))
  have hk : 0≤K := by unfold K; positivity
  have iw : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  refine r14_122 p he scale ha aspect hl _ hk (fun n η => min 1 ((1+|η|)/n))
    (fun n η => ⟨le_min zero_le_one (by positivity),min_le_right _ _⟩)
    ?_ (fun _ => β.integrable) iw (fun _ _ => le_rfl)
  filter_upwards [eventually_gt_atTop 0,wrapped_unit g hg] with n hn u
  intro s V Z
  let Q := packetHessian (M:=m n) (wrappedWindow g n) f
  have sym : ∀ i j,Q i j=Q j i := packet_odd_symmetric _
  exact ⟨return_matrix_measurable _ _ (bulk_time_cont V Q),
    fun η => ⟨bulk_hessian_symmetric sym V L (η/n),
      polar_bulk_mirror p (he n) s _ _ _ _,
      force_packet_bound p (he n) s hl (abs_nonneg D) u c
        (fun x hx => (d x hx).trans (le_abs_self _)) hn η⟩⟩

end
end SlabHeat3D.EulerSum
