import SlabHeat3D.M6RayGeom
import SlabHeat3D.M6Fiber
import SlabHeat3D.M6Graph

/-! # M6, R27 §4: the transformed ray integral on one fiber

`𝓡G(x)=∫_0^∞e^{-αs}R^{n}G(ray_{s/ℓ}x)ds`. On a nongrazing fiber it splits at the
first wall hit into the first leg and the reflected ray from the wall, which makes
`X↦𝓡G(X,k)` an explicit exponential primitive with `ℓ⁻¹v∂_X𝓡G=G-α𝓡G`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology
set_option maxHeartbeats 1200000

/-! ### The one-dimensional exponential primitive -/

theorem exp_mul_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) (c : ℝ) {X : ℝ} (hX : X ≤ 1) :
    IntegrableOn (fun Y => Real.exp (c*Y)*g Y) (Ioc 0 X) :=
  IntegrableOn.continuousOn_mul_of_subset (K:=Icc 0 1)
    (by fun_prop : Continuous fun Y : ℝ => Real.exp (c*Y)).continuousOn
    (hg.mono_set (Ioc_subset_Ioc_right hX)) isCompact_Icc measurableSet_Ioc
    (fun Y hY => ⟨hY.1.le, hY.2.trans hX⟩)

theorem exp_primitive {c κ B : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) {X : ℝ}
    (hX : X ∈ Icc (0:ℝ) 1) :
    Real.exp (-c*X)*(B+κ*∫ Y in Ioc 0 X, Real.exp (c*Y)*g Y)=
      B+∫ Y in Ioc 0 X, (κ*g Y-c*(Real.exp (-c*Y)*(B+κ*∫ Z in Ioc 0 Y, Real.exp (c*Z)*g Z))) := by
  let F := fun Y : ℝ => -c*Real.exp (-c*Y)
  let G := fun Y : ℝ => κ*(Real.exp (c*Y)*g Y)
  have hF : IntegrableOn F (Ioc 0 X) := (by fun_prop : Continuous F).integrableOn_Ioc
  have hG : IntegrableOn G (Ioc 0 X) := (exp_mul_integrable hg c hX.2).const_mul κ
  have pp := primitive_parts hX.1 hF hG 1 B
  have eF : ∀ Y, 0 ≤ Y → 1+∫ Z in Ioc 0 Y, F Z=Real.exp (-c*Y) := by
    intro Y hY
    have := exp_integral_identity (-c) Y hY
    simp only [F]; rw [integral_const_mul]; linarith
  have eG : ∀ Y, (∫ Z in Ioc 0 Y, G Z)=κ*∫ Z in Ioc 0 Y, Real.exp (c*Z)*g Z :=
    fun Y => integral_const_mul _ _
  rw [eF X hX.1, eG] at pp
  have e : (∫ Y in Ioc 0 X, ((1+∫ Z in Ioc 0 Y, F Z)*G Y+F Y*(B+∫ Z in Ioc 0 Y, G Z)))=
      ∫ Y in Ioc 0 X, (κ*g Y-c*(Real.exp (-c*Y)*(B+κ*∫ Z in Ioc 0 Y, Real.exp (c*Z)*g Z))) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun Y hY => ?_
    rw [eF Y hY.1.le, eG]
    have e1 : Real.exp (-c*Y)*Real.exp (c*Y)=1 := by rw [← Real.exp_add]; simp
    simp only [F, G]
    linear_combination (κ*g Y)*e1
  rw [e] at pp
  linarith

/-! ### Change of variables on the first leg -/

theorem leg_back_integral {α q X : ℝ} (hq : 0<q) (hX : 0 ≤ X) (g : ℝ → ℝ) :
    (∫ s in Ioc 0 (X/q), Real.exp (-α*s)*g (X-q*s))=
      q⁻¹*∫ Y in Ioc 0 X, Real.exp (-(α/q)*(X-Y))*g Y := by
  rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le hX]
  have := intervalIntegral.integral_comp_sub_mul (a:=0) (b:=X/q)
    (fun Y => Real.exp (-(α/q)*(X-Y))*g Y) hq.ne' X
  simp only [mul_zero, sub_zero, smul_eq_mul] at this
  rw [show X-q*(X/q)=0 by field_simp; ring] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show Real.exp (-α*s)*g (X-q*s)=Real.exp (-(α/q)*(X-(X-q*s)))*g (X-q*s)
  congr 2
  field_simp; ring

theorem leg_fwd_integral {α q X : ℝ} (hq : 0<q) (hX : X ≤ 1) (g : ℝ → ℝ) :
    (∫ s in Ioc 0 ((1-X)/q), Real.exp (-α*s)*g (X+q*s))=
      q⁻¹*∫ Y in Ioc X 1, Real.exp (-(α/q)*(Y-X))*g Y := by
  have h1 : 0 ≤ 1-X := by linarith
  rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le hX]
  have := intervalIntegral.integral_comp_add_mul (a:=0) (b:=(1-X)/q)
    (fun Y => Real.exp (-(α/q)*(Y-X))*g Y) hq.ne' X
  simp only [mul_zero, add_zero, smul_eq_mul] at this
  rw [show X+q*((1-X)/q)=1 by field_simp; ring] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show Real.exp (-α*s)*g (X+q*s)=Real.exp (-(α/q)*(X+q*s-X))*g (X+q*s)
  congr 2
  field_simp; ring

theorem leg_back_integrable {α q X : ℝ} (hq : 0<q) (hX : X ∈ Icc (0:ℝ) 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 1)) :
    IntegrableOn (fun s => Real.exp (-α*s)*g (X-q*s)) (Ioc 0 (X/q)) := by
  have i0 : IntervalIntegrable g volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).2 (hg.mono_set (Ioc_subset_Ioc_right hX.2))
  have i1 := (i0.comp_sub_left X).symm
  simp only [sub_zero, sub_self] at i1
  have i2 := i1.comp_mul_left (c:=q)
  simp only [zero_div] at i2
  have i3 := i2.continuousOn_mul (g:=fun s => Real.exp (-α*s))
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-α*s)).continuousOn
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (div_nonneg hX.1 hq.le)).1 i3

theorem leg_fwd_integrable {α q X : ℝ} (hq : 0<q) (hX : X ∈ Icc (0:ℝ) 1) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 1)) :
    IntegrableOn (fun s => Real.exp (-α*s)*g (X+q*s)) (Ioc 0 ((1-X)/q)) := by
  have i0 : IntervalIntegrable g volume X 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.2).2 (hg.mono_set (Ioc_subset_Ioc_left hX.1))
  have i1 := i0.comp_add_left X
  simp only [sub_self] at i1
  have i2 := i1.comp_mul_left (c:=q)
  simp only [zero_div] at i2
  have i3 := i2.continuousOn_mul (g:=fun s => Real.exp (-α*s))
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-α*s)).continuousOn
  have h1 : (0:ℝ) ≤ (1-X)/q := div_nonneg (by linarith [hX.2]) hq.le
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 i3

/-! ### The ray integral and its first-hit split -/

/-- The integrand of `𝓡G(x)`. -/
def rayIntegrand (ν ℓ α : ℝ) (G : PacketPoint → ℝ) (x : PacketPoint) (s : ℝ) : ℝ :=
  Real.exp (-α*s)*rayEnergy ν false (s/ℓ) x*G (slabRay ν false (s/ℓ) x)

/-- `𝓡G(x)=∫_0^∞e^{-αs}R^{n}G(ray_{s/ℓ}x)ds`, at every point. -/
def rayInt (ν ℓ α : ℝ) (G : PacketPoint → ℝ) (x : PacketPoint) : ℝ :=
  ∫ s in Ioi 0, rayIntegrand ν ℓ α G x s

def fiberTravel (ν k : ℝ) (y z : WaveCircle) := normalTravel (limitingNormalMass ν y z) k
def fiberSpan (k X : ℝ) := firstSpan (firstWall false k) X
def fiberHit (ν ℓ k X : ℝ) (y z : WaveCircle) := ℓ*fiberSpan k X/fiberTravel ν k y z
def fiberReturn (k : ℝ) (y z : WaveCircle) : PacketPoint :=
  (wallPos (firstWall false k),((-k:ℝ):WaveCircle),y,z)
def fiberRefl (ν k : ℝ) (y z : WaveCircle) := wallReflectivity (limitingNormalMass ν y z) k

theorem ioi_shift_real (g : ℝ → ℝ) (b : ℝ) :
    (∫ t in Ioi b, g (t-b))=∫ s in Ioi 0, g s := by
  have m := measurePreserving_sub_right (volume : Measure ℝ) b
  have e := m.setIntegral_preimage_emb (measurableEmbedding_subRight b) g (Ioi 0)
  rwa [show (fun t => t-b) ⁻¹' Ioi 0=Ioi b by ext t; simp] at e

theorem ioi_shift_integrable {g : ℝ → ℝ} {b : ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g (t-b)) (Ioi b) := by
  have m := measurePreserving_sub_right (volume : Measure ℝ) b
  have e := (m.integrableOn_comp_preimage (measurableEmbedding_subRight b) (f:=g) (s:=Ioi 0)).2 hg
  rwa [show (fun t => t-b) ⁻¹' Ioi 0=Ioi b by ext t; simp] at e

variable {ν : ℝ} (p : 0<ν)

include p in
/-- **The first-hit split.** -/
theorem ray_split {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1)
    (h1 : IntegrableOn (fun s => Real.exp (-α*s)*G (firstSpan (firstWall false k)
      (fiberSpan k X-fiberTravel ν k y z*(s/ℓ)),(k:WaveCircle),y,z)) (Ioc 0 (fiberHit ν ℓ k X y z)))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0)) :
    IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi 0) ∧
    rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=
      (∫ s in Ioc 0 (fiberHit ν ℓ k X y z), Real.exp (-α*s)*G (firstSpan (firstWall false k)
        (fiberSpan k X-fiberTravel ν k y z*(s/ℓ)),(k:WaveCircle),y,z))+
      Real.exp (-α*fiberHit ν ℓ k X y z)*fiberRefl ν k y z*rayInt ν ℓ α G (fiberReturn k y z) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  have hf : 0 ≤ fiberSpan k X := (first_span_mem hX).1
  set τ := fiberTravel ν k y z with eτ
  set s0 := fiberHit ν ℓ k X y z with es0
  have hs0 : 0 ≤ s0 := by simp only [s0, fiberHit]; positivity
  let φ := rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)
  let ψ := rayIntegrand ν ℓ α G (fiberReturn k y z)
  let L := fun s => Real.exp (-α*s)*G (firstSpan (firstWall false k)
      (fiberSpan k X-τ*(s/ℓ)),(k:WaveCircle),y,z)
  have eq1 : ∀ s ∈ Ioo 0 s0, φ s=L s := by
    intro s hs
    have ha : 0 ≤ s/ℓ := div_nonneg hs.1.le hl.le
    have hlt : τ*(s/ℓ)<fiberSpan k X := by
      have := hs.2; simp only [s0, fiberHit] at this
      rw [lt_div_iff₀ hτ] at this
      rw [mul_div_assoc', div_lt_iff₀ hl]; linarith
    obtain ⟨e1, e2⟩ := ray_first_leg (ν:=ν) (y:=y) (z:=z) ha hlt
    simp only [φ, rayIntegrand, L, e1, e2, mul_one]; rfl
  have eq2 : ∀ s ∈ Ici s0, φ s=Real.exp (-α*s0)*fiberRefl ν k y z*ψ (s-s0) := by
    intro s hs
    have hge : fiberSpan k X ≤ τ*(s/ℓ) := by
      have := hs; simp only [mem_Ici, s0, fiberHit] at this
      rw [div_le_iff₀ hτ] at this
      rw [mul_div_assoc', le_div_iff₀ hl]; linarith
    obtain ⟨e1, e2⟩ := ray_wall_step p (X:=X) (k:=k) (a:=s/ℓ) (y:=y) (z:=z) hk hge
    have ea : (s-s0)/ℓ=s/ℓ-firstSpan (firstWall false k) X/normalTravel (limitingNormalMass ν y z) k := by
      have : normalTravel (limitingNormalMass ν y z) k=τ := rfl
      rw [this]; simp only [s0, fiberHit, ← eτ, fiberSpan]; field_simp
    simp only [φ, ψ, rayIntegrand, e1, e2]
    rw [ea]
    have : Real.exp (-α*s)=Real.exp (-α*s0)*Real.exp (-α*(s-s0)) := by rw [← Real.exp_add]; ring_nf
    rw [this]; simp only [fiberRefl, fiberReturn, fiberSpan]; ring
  have iL : IntegrableOn φ (Ioc 0 s0) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h1 ⊢
    exact h1.congr_fun (fun s hs => (eq1 s hs).symm) measurableSet_Ioo
  have iR : IntegrableOn φ (Ioi s0) := by
    have := (ioi_shift_integrable (b:=s0) h2).const_mul (Real.exp (-α*s0)*fiberRefl ν k y z)
    exact IntegrableOn.congr_fun this (fun s hs => (eq2 s (mem_Ici.2 (le_of_lt hs))).symm) measurableSet_Ioi
  have U : Ioc 0 s0 ∪ Ioi s0=Ioi 0 := Ioc_union_Ioi_eq_Ioi hs0
  refine ⟨U ▸ iL.union iR, ?_⟩
  show (∫ s in Ioi 0, φ s)=_
  rw [← U, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi iL iR]
  congr 1
  · rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo eq1
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => eq2 s (mem_Ici.2 (le_of_lt hs))),
      integral_const_mul, ioi_shift_real]
    rfl

/-! ### The fiber formulas -/

theorem velocity_coe (ν k : ℝ) (y z : WaveCircle) :
    normalVelocity ν ((k:WaveCircle),y,z)=
      Real.sin k/bandFrequency (limitingNormalMass ν y z) k := by
  unfold normalVelocity bandFrequency
  rw [(normal_angle_trig k).1, (normal_angle_trig k).2]

theorem travel_pos_sin {ν k : ℝ} {y z : WaveCircle} (hk : 0<Real.sin k) :
    fiberTravel ν k y z=normalVelocity ν ((k:WaveCircle),y,z) := by
  rw [velocity_coe, fiberTravel, normalTravel, abs_of_pos hk]

theorem travel_neg_sin {ν k : ℝ} {y z : WaveCircle} (hk : Real.sin k<0) :
    fiberTravel ν k y z=-normalVelocity ν ((k:WaveCircle),y,z) := by
  rw [velocity_coe, fiberTravel, normalTravel, abs_of_neg hk, neg_div]

theorem wall_pos_sin {k : ℝ} (hk : 0<Real.sin k) : firstWall false k=false := by
  simp [firstWall, waveSign]; linarith

theorem wall_neg_sin {k : ℝ} (hk : Real.sin k<0) : firstWall false k=true := by
  simp [firstWall, waveSign, hk]

include p in
/-- **The fiber formula, `v>0`.** -/
theorem ray_fiber_pos {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : 0<Real.sin k) (hX : X ∈ Icc (0:ℝ) 1)
    (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0)) :
    IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi 0) ∧
    rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=
      Real.exp (-(α*ℓ/fiberTravel ν k y z)*X)*(fiberRefl ν k y z*rayInt ν ℓ α G (fiberReturn k y z)+
        (ℓ/fiberTravel ν k y z)*∫ Y in Ioc 0 X,
          Real.exp ((α*ℓ/fiberTravel ν k y z)*Y)*G (Y,(k:WaveCircle),y,z)) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk.ne'
  set τ := fiberTravel ν k y z with eτ
  have hw := wall_pos_sin hk
  have hq : 0<τ/ℓ := div_pos hτ hl
  let g := fun Y => G (Y,(k:WaveCircle),y,z)
  have eL : (fun s => Real.exp (-α*s)*G (firstSpan (firstWall false k)
      (fiberSpan k X-τ*(s/ℓ)),(k:WaveCircle),y,z))=fun s => Real.exp (-α*s)*g (X-(τ/ℓ)*s) := by
    funext s; simp only [g, fiberSpan, hw, firstSpan, Bool.false_eq_true, ↓reduceIte]
    congr 3; ring
  have eH : fiberHit ν ℓ k X y z=X/(τ/ℓ) := by
    simp only [fiberHit, fiberSpan, hw, firstSpan, Bool.false_eq_true, ↓reduceIte, ← eτ]
    field_simp
  have h1 := leg_back_integrable (α:=α) hq hX hG
  rw [← eL, ← eH] at h1
  obtain ⟨i, e⟩ := ray_split p hl hk.ne' hX h1 h2
  refine ⟨i, ?_⟩
  rw [e, eL, eH, leg_back_integral hq hX.1]
  have ex : ∀ Y, Real.exp (-(α/(τ/ℓ))*(X-Y))=Real.exp (-(α*ℓ/τ)*X)*Real.exp ((α*ℓ/τ)*Y) := by
    intro Y; rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [ex, mul_assoc, integral_const_mul]
  rw [show Real.exp (-α*(X/(τ/ℓ)))=Real.exp (-(α*ℓ/τ)*X) by congr 1; field_simp]
  rw [inv_div]; ring

include p in
/-- **The fiber formula, `v<0`.** -/
theorem ray_fiber_neg {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k<0) (hX : X ∈ Icc (0:ℝ) 1)
    (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0)) :
    IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi 0) ∧
    rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=
      Real.exp ((α*ℓ/fiberTravel ν k y z)*X)*(Real.exp (-(α*ℓ/fiberTravel ν k y z))*
        fiberRefl ν k y z*rayInt ν ℓ α G (fiberReturn k y z)+
        (ℓ/fiberTravel ν k y z)*∫ Y in Ioc X 1,
          Real.exp (-(α*ℓ/fiberTravel ν k y z)*Y)*G (Y,(k:WaveCircle),y,z)) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk.ne
  set τ := fiberTravel ν k y z with eτ
  have hw := wall_neg_sin hk
  have hq : 0<τ/ℓ := div_pos hτ hl
  let g := fun Y => G (Y,(k:WaveCircle),y,z)
  have eL : (fun s => Real.exp (-α*s)*G (firstSpan (firstWall false k)
      (fiberSpan k X-τ*(s/ℓ)),(k:WaveCircle),y,z))=fun s => Real.exp (-α*s)*g (X+(τ/ℓ)*s) := by
    funext s; simp only [g, fiberSpan, hw, firstSpan, ↓reduceIte]
    congr 3; ring
  have eH : fiberHit ν ℓ k X y z=(1-X)/(τ/ℓ) := by
    simp only [fiberHit, fiberSpan, hw, firstSpan, ↓reduceIte, ← eτ]
    field_simp
  have h1 := leg_fwd_integrable (α:=α) hq hX hG
  rw [← eL, ← eH] at h1
  obtain ⟨i, e⟩ := ray_split p hl hk.ne hX h1 h2
  refine ⟨i, ?_⟩
  rw [e, eL, eH, leg_fwd_integral hq hX.2]
  have ex : ∀ Y, Real.exp (-(α/(τ/ℓ))*(Y-X))=Real.exp ((α*ℓ/τ)*X)*Real.exp (-(α*ℓ/τ)*Y) := by
    intro Y; rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [ex, mul_assoc, integral_const_mul]
  rw [show Real.exp (-α*((1-X)/(τ/ℓ)))=Real.exp ((α*ℓ/τ)*X)*Real.exp (-(α*ℓ/τ)) by
    rw [← Real.exp_add]; congr 1; field_simp; ring]
  rw [inv_div]; ring

end
end SlabHeat3D
