import SlabHeat3D.M7Cell

/-! # M7, R27 §3: the derivative term of an even state is odd

For a state `E` of the graph space, `E` is normal-even, so on almost every
fiber the primitives `E(·,ϑk)` and `E(·,k)` agree almost everywhere. Their
difference `∫_0^X(D(·,ϑk)-D(·,k))` is then constant on `(0,1)`, and the
Lebesgue differentiation theorem gives `D(·,ϑk)=D(·,k)` almost everywhere.
Since `v` is odd, `vD` is odd. This is what puts `v∂_xE` in the domain of
`A_-^{-1}` in (256) at `α=0`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ}

/-- A primitive which is almost everywhere constant has vanishing derivative. -/
theorem primitive_const_zero {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) {c : ℝ}
    (h : ∀ᵐ X ∂cellLaw, (∫ Y in Ioc 0 X, g Y)=c) : ∀ᵐ X ∂cellLaw, g X=0 := by
  set F := fun X : ℝ => ∫ Y in (0:ℝ)..X, g Y
  have hI : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hg
  have hcont : ContinuousOn F (uIcc 0 1) := intervalIntegral.continuousOn_primitive_interval' hI
    left_mem_uIcc
  have hU : IsOpen (Ioo (0:ℝ) 1) := isOpen_Ioo
  have ae1 : F =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _ => c := by
    have h' : ∀ᵐ X ∂volume.restrict (Ioo (0:ℝ) 1), (∫ Y in Ioc 0 X, g Y)=c :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self h
    filter_upwards [h', ae_restrict_mem measurableSet_Ioo] with X a b
    simp only [F]; rw [intervalIntegral.integral_of_le b.1.le, a]
  have eq := Measure.eqOn_open_of_ae_eq ae1 hU
    (hcont.mono (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self)) continuousOn_const
  have ldt := hI.ae_hasDerivAt_integral
  have h0 : ∀ᵐ X : ℝ, X ≠ 0 := by simp [ae_iff, measure_singleton]
  unfold cellLaw
  filter_upwards [ae_restrict_of_ae ldt, ae_restrict_of_ae h0, ae_restrict_mem measurableSet_Ico]
    with X hd hX0 hX
  have hXU : X ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hX.1 (Ne.symm hX0), hX.2⟩
  have hmem : X ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hXU
  have d := hd hmem 0 left_mem_uIcc
  have ev : F =ᶠ[𝓝 X] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hXU) eq
  have d0 : HasDerivAt F 0 X := (hasDerivAt_const X c).congr_of_eventuallyEq ev
  exact d.unique d0

namespace GraphState

/-- **On almost every fiber `D(·,ϑk)=D(·,k)`.** -/
theorem d_reflect (E : GraphState ν) : ∀ᵐ x ∂μ, E.d (x.1,reflectNormal x.2)=E.d x := by
  have hmeas : MeasurableSet {x : ℝ × SlabWave | E.d (x.1,reflectNormal x.2)=E.d (x.1,x.2)} :=
    measurableSet_eq_fun (E.d_meas.comp (measurable_fst.prodMk
      (m7_reflect_law.measurable.comp measurable_snd))) E.d_meas
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
  -- the three fiber facts at `k`
  have sw := (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (waveLaw.prod cellLaw) (cellLaw.prod waveLaw)).quasiMeasurePreserving.ae
    E.even
  have ev : ∀ᵐ k ∂waveLaw, ∀ᵐ X ∂cellLaw, E.e (X,reflectNormal k)=E.e (X,k) :=
    Measure.ae_ae_of_ae_prod sw
  filter_upwards [ev, E.fiber, m7_reflect_law.quasiMeasurePreserving.ae E.fiber] with k hev hk hk'
  obtain ⟨i1, r1⟩ := hk
  obtain ⟨i2, r2⟩ := hk'
  have hg : IntegrableOn (fun Y => E.d (Y,reflectNormal k)-E.d (Y,k)) (Ioc 0 1) := i2.sub i1
  have key : ∀ᵐ X ∂cellLaw, (∫ Y in Ioc 0 X, (E.d (Y,reflectNormal k)-E.d (Y,k)))=E.e0 k-E.e0 (reflectNormal k) := by
    filter_upwards [hev, ae_restrict_mem measurableSet_Ico] with X a hX
    have hX' : X ∈ Icc (0:ℝ) 1 := ⟨hX.1, hX.2.le⟩
    have sub : Ioc 0 X ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hX.2.le
    rw [integral_sub (i2.mono_set sub) (i1.mono_set sub)]
    have e1 := r1 X hX'
    have e2 := r2 X hX'
    linarith
  have z := primitive_const_zero hg key
  filter_upwards [z] with X hX
  linarith

/-- **`vD` is odd** for every state of the graph space. -/
theorem vgrad_odd (E : GraphState ν) : normalPullR E.vgrad=-E.vgrad := by
  apply Lp.ext
  have q := normal_point_law.quasiMeasurePreserving
  filter_upwards [normal_pullR_ae E.vgrad, q.ae E.vd_mem.coeFn_toLp, E.vd_mem.coeFn_toLp,
    Lp.coeFn_neg E.vgrad, E.d_reflect] with x a b c d r
  rw [a, d, Pi.neg_apply]
  change E.vd_mem.toLp _ (x.1,reflectNormal x.2)=-(E.vd_mem.toLp _ x)
  rw [b, c]
  simp only [velocity_reflect, r]; ring

theorem grad_odd (E : GraphState ν) (ℓ : ℝ) : normalPullR (E.grad ℓ)=-E.grad ℓ := by
  change normalPullR (ℓ⁻¹ • E.vgrad)=-(ℓ⁻¹ • E.vgrad)
  rw [map_smul, vgrad_odd, smul_neg]

/-- `E` is even. -/
theorem vec_even (E : GraphState ν) : normalPullR E.vec=E.vec := by
  apply Lp.ext
  have q := normal_point_law.quasiMeasurePreserving
  filter_upwards [normal_pullR_ae E.vec, q.ae E.e_mem.coeFn_toLp, E.e_mem.coeFn_toLp, E.even]
    with x a b c d
  rw [a]
  change E.e_mem.toLp _ (x.1,reflectNormal x.2)=E.e_mem.toLp _ x
  rw [b, c, d]

end GraphState

end
end SlabHeat3D
