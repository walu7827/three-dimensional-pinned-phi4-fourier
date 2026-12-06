import SlabHeat3D.Inner148Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ} {L : ℕ → ℝ} (lo : ∀ n,0≤L n) (hi : ∀ᶠ n in atTop,L n≤B*n)
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

include scale lo hi hd aspect
theorem faceInner148 {α δ : ℝ} (ha : 0<α) (d : 0<δ) (h : δ≤B) :
    Fades128 (fun n η => faceAngularDensity n (α*ε n^2) δ B η*
      boardQuartic148 (m:=m) p a 2 L B (fun n V η => faceHessian V (η/n)) n η) := by
  obtain ⟨K,_,b⟩ := face_density_sequence ha d h ε scale
  have iw := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((2:ℕ):ℝ)))).const_mul K
  refine weightedInner148 p a scale lo hi hd aspect (d.trans_le h) (fun n V η => faceHessian V (η/n))
    ?_ ?_ (by norm_num : (0:ℝ)≤1/2)
    (Eventually.of_forall fun n s _ => face_hessian_bound p zero_le_one (a n) s _)
    (fun n => (b n).1) iw ?_
  · intro n s i j
    let V := W n s
    have z : faceTimeHessian V=transportedHessian V faceInitial := (funext (transport_face V)).symm
    change Measurable (fun η : ℝ => faceHessian V (η/n) i j)
    simp_rw [←integrated_face,z]
    exact return_matrix_measurable _ _ (transport_cont V faceInitial) i j
  · intro n s η
    exact ⟨face_hessian_symmetric _ _,face_hessian_mirror p (a n) s _⟩
  · intro n η
    refine (mul_le_mul_of_nonneg_right ((b n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp

include hg
theorem packetInner148 (hb : 0<B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (β : 𝓢(ℝ,ℂ)) :
    Fades128 (fun n η => β η*boardQuartic148 (m:=m) p a 2 L B (fun n V η =>
      bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n)) n η) := by
  obtain ⟨d,k,b,_⟩ := smooth_bulk_tail p hd hb.le ε m a scale aspect g hg f hf
  have iw : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  refine weightedInner148 (b:=fun _ η => β η) p a scale lo hi hd aspect hb (fun n V η =>
    bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n))
    ?_ ?_ k ?_ (fun _ => β.integrable) iw (fun _ _ => le_rfl)
  · intro n s
    exact return_matrix_measurable _ _ (bulk_time_cont (W n s) (packetHessian (wrappedWindow g n) f))
  · intro n s η
    exact ⟨bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _,polar_bulk_mirror p (a n) s _ _ _ _⟩
  · filter_upwards [b] with n h
    intro s η
    let X := Matrix.of (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n))
    have v : ‖energyOp X‖≤d := h.choose_spec η
    exact row_frame_pair (frame44_op (A:=X) v)

theorem bulkInner148 (hb : 0<B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardQuartic148 (m:=m) p a 2 L B (fun n V η => bulkSumInput V (wrappedWindow g n) B η β l)) := by
  induction l with
  | nil =>
    have z : Fades128 (fun _ _ => 0) :=
      ⟨Eventually.of_forall fun _ => integrable_zero _ _ _,by simp⟩
    apply z.congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardQuartic148,dif_pos h.1,bulkSumInput,List.map_nil,List.sum_nil]
    exact (map_zero (quarticMap148 (M:=m n) p (a n) h.1 2 h.2
      (by positivity : 0≤B*n) (L n) (η/n))).symm
  | cons u l ih =>
    have k := packetInner148 p a scale lo hi hd aspect g hg hb (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1) (β u)
    apply (k.add ih).congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardQuartic148,dif_pos h.1]
    exact (quarticLinear148 (M:=m n) p (a n) h.1 2 h.2 (by positivity : 0≤B*n)
      (L n) (η/n) (β u η) (productInput (W n h.1) (wrappedWindow g n) B η u)
      (bulkSumInput (W n h.1) (wrappedWindow g n) B η β l)).symm

/-- The actual (119) input, with the original weights and n/(n+1).
The ii read disappears for each fixed list before the list limit. -/
theorem r17_inner_total {α δ : ℝ} (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardQuartic148 (m:=m) p a 2 L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)) := by
  have hb := d.trans_le hB
  have b := faceInner148 (m:=m) p a scale lo hi hd aspect ha d hB
  have c := bulkInner148 p a scale lo hi hd aspect g hg hb β l
  apply (b.add (c.mul ratio128)).congr
  filter_upwards [fourth_boards p a scale] with n h
  intro η
  simp only [boardQuartic148,dif_pos h.1,totalInput]
  let f := quarticMap148 (M:=m n) p (a n) h.1 2 h.2 (by positivity : 0≤B*n) (L n) (η/n)
  let x := faceHessian (W n h.1) (η/n)
  let y := bulkSumInput (W n h.1) (wrappedWindow g n) B η β l
  let b := faceAngularDensity n (α*ε n^2) δ B η
  let c := (n:ℂ)/(n+1)
  change b*f x+c*f y=f (b • x+c • y)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end
end SlabHeat3D.EulerSum
