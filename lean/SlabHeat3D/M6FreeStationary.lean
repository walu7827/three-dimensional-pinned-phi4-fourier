import SlabHeat3D.M6LegPrimitive
import SlabHeat3D.M6RayLaplace

/-! # M6, R27 §4 (K2): the collisionless stationary state

`h^f(x)=α∫_0^∞e^{-αr}\mathrm{Re}\,h_0(r,x)dr` with `h_0` the zero-collision step. On a nongrazing
fiber it is the impact series `∑_i \mathrm{Re}(m_i)e^{-αℓt_i}`. Splitting off the first impact
gives `h^f(X,k)=e^{-αs_0}(R\,h^f(\text{wall},ϑk)+(1-R)t_w)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {ν : ℝ} (p : 0<ν)

/-- The collisionless stationary state, at every point. -/
def freeStat (ν ℓ α : ℝ) (x : PacketPoint) : ℝ :=
  α*∫ r in Ioi 0, Real.exp (-α*r)*(zeroCollisionStep ν ℓ (ℓ*x.1) r x.2).re

/-- `∫_0^∞e^{-αr}1_{a≤r}dr=e^{-αa}/α`. -/
theorem step_laplace {α a : ℝ} (hα : 0<α) (ha : 0 ≤ a) :
    (∫ r in Ioi 0, Real.exp (-α*r)*(if a ≤ r then (1:ℝ) else 0))=Real.exp (-α*a)/α := by
  have ne : ∀ᵐ r ∂(volume : Measure ℝ), r≠a := by
    simp [ae_iff, measure_singleton]
  have e1 : (fun r => Real.exp (-α*r)*(if a ≤ r then (1:ℝ) else 0)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi a).indicator fun r => Real.exp (-α*r) := by
    filter_upwards [ae_restrict_of_ae ne] with r hr
    simp only [indicator, mem_Ioi]
    by_cases h1 : a ≤ r
    · have h2 : a<r := lt_of_le_of_ne h1 (Ne.symm hr)
      simp [h1, h2]
    · have h2 : ¬ a<r := fun h => h1 h.le
      simp [h1, h2]
  rw [integral_congr_ae e1, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right ha, integral_exp_mul_Ioi (by linarith : -α<0) a]
  field_simp

/-- The real impact sign. -/
def impactSignR (v : Bool) : ℝ := if v then -1 else 1

theorem impact_sign_real (v : Bool) : impactSign v=(impactSignR v:ℂ) := by
  unfold impactSign impactSignR; split_ifs <;> simp

theorem impact_sign_abs (v : Bool) : |impactSignR v|=1 := by
  unfold impactSignR; split_ifs <;> simp

/-- The real impact weight `Re m_i=±(1-R)R^i/2`. -/
def impactWeight (d k : ℝ) (s : Bool) (i : ℕ) : ℝ :=
  impactSignR (imageWall (firstWall s k) i)*((1-wallReflectivity d k)*wallReflectivity d k^i/2)

theorem hit_mass_real (d k : ℝ) (s : Bool) (i : ℕ) :
    hitMass d k s i=(impactWeight d k s i:ℂ) := by
  rw [hitMass, impact_sign_real, impactWeight, Complex.ofReal_mul]

theorem impact_weight_bound {d : ℝ} (hd : 0<d) {k : ℝ} (hk : Real.sin k≠0) (s : Bool) (i : ℕ) :
    |impactWeight d k s i| ≤ wallReflectivity d k^i := by
  have h0 := wall_reflectivity_nonneg d k
  have h1 := wall_reflectivity_lt_one hd hk
  have h2 := pow_nonneg h0 i
  rw [impactWeight, abs_mul, impact_sign_abs, one_mul,
    abs_of_nonneg (by have : 0 ≤ 1-wallReflectivity d k := by linarith
                      positivity)]
  nlinarith

theorem zero_step_re {ℓ X k r : ℝ} {y z : WaveCircle} (hl : 0<ℓ) (hk : Real.sin k≠0) (hd : 0<limitingNormalMass ν y z) :
    (zeroCollisionStep ν ℓ (ℓ*X) r ((k:WaveCircle),y,z)).re=
      ∑' i, impactWeight (limitingNormalMass ν y z) k false i*
        (if ℓ*impactTime (limitingNormalMass ν y z) X false k i ≤ r then (1:ℝ) else 0) := by
  set d := limitingNormalMass ν y z
  unfold zeroCollisionStep
  rw [mul_div_cancel_left₀ _ hl.ne', face_read_ray, if_neg hk]
  unfold rayRead
  have sm : Summable fun i => hitMass d k false i*hitBy (ℓ*impactTime d X false k i) r := by
    refine Summable.of_norm_bounded (g:=fun i => wallReflectivity d k^i)
      (summable_geometric_of_lt_one (wall_reflectivity_nonneg d k) (wall_reflectivity_lt_one hd hk))
      (fun i => ?_)
    rw [norm_mul]
    have a : ‖hitMass d k false i‖ ≤ wallReflectivity d k^i := by
      rw [hit_mass_real, Complex.norm_real, Real.norm_eq_abs]
      exact impact_weight_bound hd hk false i
    exact (mul_le_of_le_one_right (norm_nonneg _) (hit_by_bound _ _)).trans a
  rw [Complex.re_tsum sm]
  refine tsum_congr fun i => ?_
  rw [hit_mass_real]
  unfold hitBy
  split_ifs <;> simp

theorem impact_time_nonneg {d X k : ℝ} (hd : 0<d) (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1)
    (s : Bool) (i : ℕ) : 0 ≤ impactTime d X s k i := by
  have := (first_span_mem (w:=firstWall s k) hX).1
  have := normal_travel_pos hd hk
  unfold impactTime; positivity

include p in
/-- **The impact series** `h^f=∑_iRe(m_i)e^{-αℓt_i}`. -/
theorem free_stat_series {ℓ α X k : ℝ} {y z : WaveCircle} (hl : 0<ℓ) (hα : 0<α)
    (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1) :
    freeStat ν ℓ α (X,(k:WaveCircle),y,z)=
      ∑' i, impactWeight (limitingNormalMass ν y z) k false i*
        Real.exp (-α*(ℓ*impactTime (limitingNormalMass ν y z) X false k i)) := by
  have hd := limit_mass_positive p y z
  set d := limitingNormalMass ν y z
  set R := wallReflectivity d k
  have hR0 : 0 ≤ R := wall_reflectivity_nonneg d k
  have hR1 : R<1 := wall_reflectivity_lt_one hd hk
  let a := fun i => impactWeight d k false i
  let T := fun i => ℓ*impactTime d X false k i
  have hT : ∀ i, 0 ≤ T i := fun i => mul_nonneg hl.le (impact_time_nonneg hd hk hX false i)
  let F := fun (i : ℕ) (r : ℝ) => Real.exp (-α*r)*(a i*(if T i ≤ r then (1:ℝ) else 0))
  have bF : ∀ i r, ‖F i r‖ ≤ R^i*Real.exp (-α*r) := by
    intro i r
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := impact_weight_bound hd hk false i
    have : |(if T i ≤ r then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have := abs_nonneg (a i)
    calc Real.exp (-α*r)*(|a i| * |(if T i ≤ r then (1:ℝ) else 0)|)
        ≤ Real.exp (-α*r)*(R^i*1) := by gcongr
      _ = _ := by ring
  have mF : ∀ i, Measurable (F i) := fun i =>
    (Real.measurable_exp.comp (measurable_id.const_mul _)).mul (measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const))
  have iF : ∀ i, Integrable (F i) (volume.restrict (Ioi 0)) := fun i =>
    Integrable.mono' ((exp_decay_integrable hα).const_mul (R^i)) (mF i).aestronglyMeasurable
      (Eventually.of_forall fun r => bF i r)
  have sF : Summable fun i => ∫ r in Ioi 0, ‖F i r‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
      ((summable_geometric_of_lt_one hR0 hR1).mul_right (1/α))
    calc (∫ r in Ioi 0, ‖F i r‖) ≤ ∫ r in Ioi 0, R^i*Real.exp (-α*r) :=
          integral_mono (iF i).norm ((exp_decay_integrable hα).const_mul _) (fun r => bF i r)
      _ = R^i*(1/α) := by rw [integral_const_mul, decay_integral hα]
  have eF : ∀ i, (∫ r in Ioi 0, F i r)=a i*Real.exp (-α*T i)/α := by
    intro i
    have : (fun r => F i r)=fun r => a i*(Real.exp (-α*r)*(if T i ≤ r then (1:ℝ) else 0)) := by
      funext r; simp only [F]; ring
    rw [this, integral_const_mul, step_laplace hα (hT i)]; ring
  unfold freeStat
  have er : ∀ r, Real.exp (-α*r)*(zeroCollisionStep ν ℓ (ℓ*(X,(k:WaveCircle),y,z).1) r
      (X,(k:WaveCircle),y,z).2).re=∑' i, F i r := by
    intro r
    show Real.exp (-α*r)*(zeroCollisionStep ν ℓ (ℓ*X) r ((k:WaveCircle),y,z)).re=_
    rw [zero_step_re hl hk hd, ← tsum_mul_left]
  simp only [er]
  rw [← integral_tsum_of_summable_integral_norm iF sF]
  simp only [eF]
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [a, T]
  field_simp

theorem wall_pos_mem (w : Bool) : wallPos w ∈ Icc (0:ℝ) 1 := by
  cases w <;> simp [wallPos]

theorem impact_weight_succ {d k : ℝ} (hk : Real.sin k≠0) (i : ℕ) :
    impactWeight d k false (i+1)=wallReflectivity d k*impactWeight d (-k) false i := by
  unfold impactWeight
  rw [first_wall_neg hk, image_wall_flip, wall_reflectivity_neg]
  simp only [imageWall]; ring

include p in
/-- **The first-impact split of the free state**:
`h^f(X,k)=e^{-αs_0}(R\,h^f(	ext{wall},ϑk)+m_0)`. -/
theorem free_stat_split {ℓ α X k : ℝ} {y z : WaveCircle} (hl : 0<ℓ) (hα : 0<α)
    (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1) :
    freeStat ν ℓ α (X,(k:WaveCircle),y,z)=Real.exp (-α*fiberHit ν ℓ k X y z)*
      (fiberRefl ν k y z*freeStat ν ℓ α (fiberReturn k y z)+
        impactWeight (limitingNormalMass ν y z) k false 0) := by
  have hd := limit_mass_positive p y z
  set d := limitingNormalMass ν y z with ed
  have hk' : Real.sin (-k)≠0 := by rw [Real.sin_neg]; exact neg_ne_zero.2 hk
  have hτ := normal_travel_pos hd hk
  rw [free_stat_series p hl hα hk hX]
  have er : freeStat ν ℓ α (fiberReturn k y z)=∑' i, impactWeight d (-k) false i*
      Real.exp (-α*(ℓ*impactTime d (wallPos (firstWall false k)) false (-k) i)) :=
    free_stat_series p hl hα hk' (wall_pos_mem _)
  rw [er]
  have sm : Summable fun i => impactWeight d k false i*Real.exp (-α*(ℓ*impactTime d X false k i)) := by
    refine Summable.of_norm_bounded (g:=fun i => wallReflectivity d k^i)
      (summable_geometric_of_lt_one (wall_reflectivity_nonneg d k) (wall_reflectivity_lt_one hd hk))
      (fun i => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := impact_weight_bound hd hk false i
    have : Real.exp (-α*(ℓ*impactTime d X false k i)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := impact_time_nonneg hd hk hX false i
      have : 0 ≤ α*(ℓ*impactTime d X false k i) := by positivity
      linarith
    nlinarith [abs_nonneg (impactWeight d k false i)]
  rw [sm.tsum_eq_zero_add, ← tsum_mul_left, mul_add, ← tsum_mul_left, add_comm]
  congr 1
  · refine tsum_congr fun i => ?_
    rw [impact_weight_succ hk]
    have et : ℓ*impactTime d X false k (i+1)=fiberHit ν ℓ k X y z+
        ℓ*impactTime d (wallPos (firstWall false k)) false (-k) i := by
      unfold impactTime fiberHit fiberSpan fiberTravel
      rw [first_wall_neg hk, first_span_wall, normal_travel_neg, ← ed]
      field_simp; push_cast; ring
    rw [et, show -α*(fiberHit ν ℓ k X y z+ℓ*impactTime d (wallPos (firstWall false k)) false (-k) i)=
      -α*fiberHit ν ℓ k X y z+-α*(ℓ*impactTime d (wallPos (firstWall false k)) false (-k) i) by ring,
      Real.exp_add]
    simp only [fiberRefl, ← ed]; ring
  · have e0 : ℓ*impactTime d X false k 0=fiberHit ν ℓ k X y z := by
      unfold impactTime fiberHit fiberSpan fiberTravel; rw [← ed]; simp; ring
    rw [e0]; ring

include p in
/-- The free state is a fiber primitive with `ℓ^{-1}v∂_Xh^f=-αh^f`. -/
theorem free_stat_primitive {ℓ α k : ℝ} {y z : WaveCircle} (hl : 0<ℓ) (hα : 0<α)
    (hk : Real.sin k≠0) :
    IntegrableOn (fun Y => ℓ/normalVelocity ν ((k:WaveCircle),y,z)*
      (0-α*freeStat ν ℓ α (Y,(k:WaveCircle),y,z))) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, freeStat ν ℓ α (X,(k:WaveCircle),y,z)=freeStat ν ℓ α (0,(k:WaveCircle),y,z)+
      ∫ Y in Ioc 0 X, ℓ/normalVelocity ν ((k:WaveCircle),y,z)*
        (0-α*freeStat ν ℓ α (Y,(k:WaveCircle),y,z)) := by
  have h := leg_primitive p (α:=α) (G:=fun _ => 0) (y:=y) (z:=z) hl hk integrableOn_zero
    (fiberRefl ν k y z*freeStat ν ℓ α (fiberReturn k y z)+
      impactWeight (limitingNormalMass ν y z) k false 0)
    (u:=fun X => freeStat ν ℓ α (X,(k:WaveCircle),y,z))
    (fun X hX => by
      show freeStat ν ℓ α (X,(k:WaveCircle),y,z)=_
      rw [free_stat_split p hl hα hk hX]; simp [legInt])
  exact h

local notation "μ" => cellLaw.prod waveLaw
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- **A Bochner integral in `L²` is the pointwise integral** of a jointly integrable
representative. -/
theorem bochner_pointwise {F : ℝ → H} (hF : IntegrableOn F (Ioi 0)) {f : PacketPoint × ℝ → ℂ}
    (hf : Integrable f (Measure.prod μ P)) (he : ∀ᵐ t ∂P, ⇑(F t) =ᵐ[μ] fun x => f (x,t)) :
    ⇑(∫ t in Ioi 0, F t) =ᵐ[μ] fun x => ∫ t in Ioi 0, f (x,t) := by
  have i2 := hf.integral_prod_left
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((Lp.memLp _).integrable one_le_two).integrableOn)
    (fun s _ _ => i2.integrableOn) (fun s hs hμs => ?_)
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne, ← integral_inner hF]
  have step : ∀ᵐ t ∂P, ⟪indicatorConstLp 2 hs hμs.ne (1:ℂ), F t⟫_ℂ=∫ x in s, f (x,t) ∂μ := by
    filter_upwards [he] with t ht
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae ht)
  rw [integral_congr_ae step]
  have hint : Integrable (Function.uncurry fun x t => f (x,t))
      (Measure.prod (Measure.restrict μ s) P) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hf.restrict
  exact (integral_integral_swap hint).symm

include p in
theorem free_field_integrable {α : ℝ} (hα : 0<α) {ℓ : ℝ} :
    Integrable (fun q : PacketPoint × ℝ => decay α q.2*zeroCollisionStep ν ℓ (ℓ*q.1.1) q.2 q.1.2)
      (Measure.prod μ P) := by
  have hb : Integrable (fun q : PacketPoint × ℝ => (1/2:ℝ)*Real.exp (-α*q.2)) (Measure.prod μ P) :=
    (integrable_const (1/2:ℝ)).mul_prod (exp_decay_integrable hα)
  refine hb.mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact ((decay_cont α).comp continuous_snd).aestronglyMeasurable.mul
      ((zero_collision_meas p ℓ).comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
  · rw [norm_mul, decay_norm]
    have := zero_collision_bound p ℓ (q.2,q.1)
    unfold zeroCollisionField at this
    nlinarith [Real.exp_pos (-α*q.2), norm_nonneg (zeroCollisionStep ν ℓ (ℓ*q.1.1) q.2 q.1.2)]

include p in
/-- `ẑ` is the pointwise Laplace transform of the zero-collision step. -/
theorem free_laplace_pointwise {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) :
    ⇑(freeLaplace ν ℓ α) =ᵐ[μ] fun x => ∫ t in Ioi 0, decay α t*zeroCollisionStep ν ℓ (ℓ*x.1) t x.2 := by
  refine bochner_pointwise (free_laplace_integrable p hl hα) (free_field_integrable p hα)
    (Eventually.of_forall fun t => ?_)
  filter_upwards [Lp.coeFn_smul (decay α t) (zeroCollisionVector ν ℓ t),
    zero_collision_vector_ae p ℓ t] with x a b
  rw [a, Pi.smul_apply, b, smul_eq_mul]

include p in
/-- **`h^f=Re(αẑ)` almost everywhere.** -/
theorem free_stat_ae {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) :
    ⇑(realPart ((α:ℂ) • freeLaplace ν ℓ α)) =ᵐ[μ] freeStat ν ℓ α := by
  have hi := (free_field_integrable p hα (ℓ:=ℓ)).prod_right_ae
  filter_upwards [real_part_ae ((α:ℂ) • freeLaplace ν ℓ α),
    Lp.coeFn_smul (α:ℂ) (freeLaplace ν ℓ α), free_laplace_pointwise p hl hα, hi] with x a b c d
  rw [a, b, Pi.smul_apply, c, smul_eq_mul, Complex.re_ofReal_mul, freeStat]
  congr 1
  have := integral_re d
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [decay, Complex.re_ofReal_mul]

end
end SlabHeat3D
