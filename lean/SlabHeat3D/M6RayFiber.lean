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

/-! ### The fiber primitive -/

/-- The exponential primitive `u(X)=e^{-cX}(B+κ∫_0^Xe^{cY}g)`. -/
def expPrim (c κ B : ℝ) (g : ℝ → ℝ) (X : ℝ) : ℝ :=
  Real.exp (-c*X)*(B+κ*∫ Y in Ioc 0 X, Real.exp (c*Y)*g Y)

theorem exp_prim_continuousOn {c κ B : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) :
    ContinuousOn (expPrim c κ B g) (Icc 0 1) :=
  (by fun_prop : Continuous fun X : ℝ => Real.exp (-c*X)).continuousOn.mul
    (continuousOn_const.add (continuousOn_const.mul
      (primitive_continuousOn (exp_mul_integrable hg c le_rfl))))

theorem exp_prim_state {c κ B : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) :
    IntegrableOn (fun Y => κ*g Y-c*expPrim c κ B g Y) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, expPrim c κ B g X=expPrim c κ B g 0+
      ∫ Y in Ioc 0 X, (κ*g Y-c*expPrim c κ B g Y) := by
  refine ⟨(hg.const_mul κ).sub (((exp_prim_continuousOn hg).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self |>.const_mul c), fun X hX => ?_⟩
  have e0 : expPrim c κ B g 0=B := by simp [expPrim]
  rw [e0]; exact exp_primitive hg hX

theorem ioc_complement {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) {X : ℝ} (hX : X ∈ Icc (0:ℝ) 1) :
    (∫ Y in Ioc X 1, g Y)=(∫ Y in Ioc 0 1, g Y)-∫ Y in Ioc 0 X, g Y := by
  rw [← Ioc_union_Ioc_eq_Ioc hX.1 hX.2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hg.mono_set (Ioc_subset_Ioc_right hX.2)) (hg.mono_set (Ioc_subset_Ioc_left hX.1))]
  ring

include p in
/-- **The ray integral is a fiber primitive**: on a nongrazing fiber whose wall return is
integrable, `𝓡G(X)=𝓡G(0)+∫_0^X(ℓ/v)(G-α𝓡G)`. -/
theorem ray_fiber_primitive {ℓ α k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0)
    (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0)) :
    (∀ X ∈ Icc (0:ℝ) 1, IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi 0)) ∧
    IntegrableOn (fun Y => ℓ/normalVelocity ν ((k:WaveCircle),y,z)*
      (G (Y,(k:WaveCircle),y,z)-α*rayInt ν ℓ α G (Y,(k:WaveCircle),y,z))) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=rayInt ν ℓ α G (0,(k:WaveCircle),y,z)+
      ∫ Y in Ioc 0 X, ℓ/normalVelocity ν ((k:WaveCircle),y,z)*
        (G (Y,(k:WaveCircle),y,z)-α*rayInt ν ℓ α G (Y,(k:WaveCircle),y,z)) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  set τ := fiberTravel ν k y z with eτ
  set v := normalVelocity ν ((k:WaveCircle),y,z)
  let g := fun Y => G (Y,(k:WaveCircle),y,z)
  let R := fiberRefl ν k y z*rayInt ν ℓ α G (fiberReturn k y z)
  rcases lt_or_gt_of_ne hk with hn|hpos
  · -- `v<0`
    have hv : v=-τ := by rw [eτ, travel_neg_sin hn]; ring
    let c := -(α*ℓ/τ)
    let κ := -(ℓ/τ)
    let B := Real.exp (-(α*ℓ/τ))*R+(ℓ/τ)*∫ Y in Ioc 0 1, Real.exp (-(α*ℓ/τ)*Y)*g Y
    have eu : ∀ X ∈ Icc (0:ℝ) 1, rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=expPrim c κ B g X := by
      intro X hX
      rw [(ray_fiber_neg p hl hn hX hG h2).2, ioc_complement (exp_mul_integrable hG _ le_rfl) hX]
      simp only [expPrim, c, κ, B, R, neg_mul, neg_neg]; ring
    obtain ⟨i, e⟩ := exp_prim_state (c:=c) (κ:=κ) (B:=B) hG
    have ed : ∀ Y ∈ Ioc (0:ℝ) 1, κ*g Y-c*expPrim c κ B g Y=
        ℓ/v*(g Y-α*rayInt ν ℓ α G (Y,(k:WaveCircle),y,z)) := by
      intro Y hY; rw [eu Y (Ioc_subset_Icc_self hY), hv]; simp only [c, κ]
      field_simp; ring
    refine ⟨fun X hX => (ray_fiber_neg p hl hn hX hG h2).1,
      IntegrableOn.congr_fun i ed measurableSet_Ioc, fun X hX => ?_⟩
    rw [eu X hX, eu 0 ⟨le_rfl, zero_le_one⟩, e X hX,
      setIntegral_congr_fun measurableSet_Ioc (fun Y hY => ed Y (Ioc_subset_Ioc_right hX.2 hY))]
  · -- `v>0`
    have hv : v=τ := (travel_pos_sin hpos).symm
    let c := α*ℓ/τ
    let κ := ℓ/τ
    have eu : ∀ X ∈ Icc (0:ℝ) 1, rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=expPrim c κ R g X := by
      intro X hX
      rw [(ray_fiber_pos p hl hpos hX hG h2).2]; rfl
    obtain ⟨i, e⟩ := exp_prim_state (c:=c) (κ:=κ) (B:=R) hG
    have ed : ∀ Y ∈ Ioc (0:ℝ) 1, κ*g Y-c*expPrim c κ R g Y=
        ℓ/v*(g Y-α*rayInt ν ℓ α G (Y,(k:WaveCircle),y,z)) := by
      intro Y hY; rw [eu Y (Ioc_subset_Icc_self hY), hv]; simp only [c, κ]
      field_simp
    refine ⟨fun X hX => (ray_fiber_pos p hl hpos hX hG h2).1,
      IntegrableOn.congr_fun i ed measurableSet_Ioc, fun X hX => ?_⟩
    rw [eu X hX, eu 0 ⟨le_rfl, zero_le_one⟩, e X hX,
      setIntegral_congr_fun measurableSet_Ioc (fun Y hY => ed Y (Ioc_subset_Ioc_right hX.2 hY))]

/-! ### Integrability on almost every fiber -/

theorem wall_reflectivity_le_one {d : ℝ} (hd : 0<d) (k : ℝ) : wallReflectivity d k ≤ 1 := by
  have a := band_frequency_pos hd k
  have b := abs_nonneg (Real.sin k)
  unfold wallReflectivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (1-Real.cos k)^2+(bandFrequency d k+|Real.sin k|)^2)
    with h|h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).2 (by nlinarith)

include p in
theorem ray_energy_bounds (a : ℝ) (x : PacketPoint) :
    0 ≤ rayEnergy ν false a x ∧ rayEnergy ν false a x ≤ 1 :=
  ⟨pow_nonneg (wall_reflectivity_nonneg _ _) _,
    pow_le_one₀ (wall_reflectivity_nonneg _ _) (wall_reflectivity_le_one (limit_mass_positive p _ _) _)⟩

theorem wall_reflectivity_pos {d : ℝ} (hd : 0<d) {k : ℝ} (hk : Real.sin k≠0) :
    0<wallReflectivity d k := by
  have hc : Real.cos k≠1 := by
    intro h; apply hk
    have := Real.sin_sq_add_cos_sq k; rw [h] at this; nlinarith [sq_nonneg (Real.sin k)]
  have : 0<(1-Real.cos k)^2 := by
    have : 1-Real.cos k≠0 := sub_ne_zero.2 (Ne.symm hc)
    positivity
  unfold wallReflectivity
  apply div_pos <;> nlinarith [sq_nonneg (bandFrequency d k-|Real.sin k|),
    sq_nonneg (bandFrequency d k+|Real.sin k|)]

include p in
/-- The tail of the ray integrand after the first hit is the reflected integrand. -/
theorem ray_tail {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0) {s : ℝ} (hs : fiberHit ν ℓ k X y z ≤ s) :
    rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z) s=
      Real.exp (-α*fiberHit ν ℓ k X y z)*fiberRefl ν k y z*
        rayIntegrand ν ℓ α G (fiberReturn k y z) (s-fiberHit ν ℓ k X y z) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  set τ := fiberTravel ν k y z with eτ
  set s0 := fiberHit ν ℓ k X y z with es0
  have hge : fiberSpan k X ≤ τ*(s/ℓ) := by
    have := hs; simp only [s0, fiberHit] at this
    rw [div_le_iff₀ hτ] at this
    rw [mul_div_assoc', le_div_iff₀ hl]; linarith
  obtain ⟨e1, e2⟩ := ray_wall_step p (X:=X) (k:=k) (a:=s/ℓ) (y:=y) (z:=z) hk hge
  have ea : (s-s0)/ℓ=s/ℓ-firstSpan (firstWall false k) X/normalTravel (limitingNormalMass ν y z) k := by
    have : normalTravel (limitingNormalMass ν y z) k=τ := rfl
    rw [this]; simp only [s0, fiberHit, ← eτ, fiberSpan]; field_simp
  simp only [rayIntegrand, e1, e2]
  rw [ea]
  have : Real.exp (-α*s)=Real.exp (-α*s0)*Real.exp (-α*(s-s0)) := by rw [← Real.exp_add]; ring_nf
  rw [this]; simp only [fiberRefl, fiberReturn, fiberSpan]; ring

include p in
/-- Integrability at one point of the fiber gives it at the wall return. -/
theorem return_integrable {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1)
    (h : IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi 0)) :
    IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  set s0 := fiberHit ν ℓ k X y z with es0
  have hs0 : 0 ≤ s0 := by
    have := (first_span_mem (w:=firstWall false k) hX).1
    simp only [s0, fiberHit, fiberSpan]; positivity
  set C := Real.exp (-α*s0)*fiberRefl ν k y z
  have hC : 0<C := mul_pos (Real.exp_pos _) (wall_reflectivity_pos (k:=k) hd hk)
  have m := measurePreserving_add_right (volume : Measure ℝ) s0
  have i1 : IntegrableOn (rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (Ioi s0) :=
    h.mono_set (Ioi_subset_Ioi hs0)
  have i2 := (m.integrableOn_comp_preimage (measurableEmbedding_addRight s0)
    (f:=rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z)) (s:=Ioi s0)).2 i1
  rw [show (fun t => t+s0) ⁻¹' Ioi s0=Ioi 0 by ext t; simp] at i2
  refine IntegrableOn.congr_fun (i2.const_mul C⁻¹) (fun t ht => ?_) measurableSet_Ioi
  have e := ray_tail p (α:=α) (G:=G) (X:=X) hl hk (s:=t+s0) (by simp only [s0] at *; linarith [mem_Ioi.1 ht])
  have e' : rayIntegrand ν ℓ α G (X,(k:WaveCircle),y,z) (t+s0)=
      C*rayIntegrand ν ℓ α G (fiberReturn k y z) t := by
    rw [e, add_sub_cancel_right]
  rw [Function.comp_apply, e', ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

local notation "μ" => cellLaw.prod waveLaw
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)

theorem ray_integrand_meas {ℓ α : ℝ} {G : PacketPoint → ℝ} (hm : Measurable G) :
    Measurable (fun q : PacketPoint × ℝ => rayIntegrand ν ℓ α G q.1 q.2) := by
  have ha : Measurable (fun q : PacketPoint × ℝ => q.2/ℓ) := measurable_snd.div_const ℓ
  exact ((Real.measurable_exp.comp (measurable_snd.const_mul (-α))).mul
    (ray_energy_meas ν false ha measurable_fst)).mul (hm.comp (slab_ray_meas ν false ha measurable_fst))

include p in
/-- **Tonelli for the ray integrand**: `∫∫e^{-αs}R^n|G(ray)|≤‖G‖₁/α`. -/
theorem ray_integrand_prod {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) {G : PacketPoint → ℝ}
    (hm : Measurable G) (hi : Integrable G μ) :
    Integrable (fun q : PacketPoint × ℝ => rayIntegrand ν ℓ α G q.1 q.2) (Measure.prod μ P) := by
  have mf := ray_integrand_meas (ν:=ν) (ℓ:=ℓ) (α:=α) hm
  rw [integrable_prod_iff' mf.aestronglyMeasurable]
  have bd : ∀ s, 0 ≤ s → ∀ x, ‖rayIntegrand ν ℓ α G x s‖ ≤
      Real.exp (-α*s)*‖G (slabRay ν false (s/ℓ) x)‖ := by
    intro s _ x
    have e := ray_energy_bounds p (s/ℓ) x
    rw [rayIntegrand, norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs (rayEnergy _ _ _ _), abs_of_nonneg e.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) e.2) (Real.exp_pos _).le
  have ig : ∀ s, 0 ≤ s → Integrable (fun x => G (slabRay ν false (s/ℓ) x)) μ :=
    fun s hs => ((slab_ray_law p (div_nonneg hs hl.le) false).integrable_comp
      hm.aestronglyMeasurable).2 hi
  have nm : ∀ s, 0 ≤ s → (∫ x, ‖G (slabRay ν false (s/ℓ) x)‖ ∂μ)=∫ x, ‖G x‖ ∂μ :=
    fun s hs => by
      have m := slab_ray_law p (div_nonneg hs hl.le) false
      rw [← m.map_eq, integral_map m.measurable.aemeasurable
        (hm.norm.aestronglyMeasurable), m.map_eq]
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_, ?_⟩
  · have hs' : (0:ℝ) ≤ s := le_of_lt hs
    refine Integrable.mono' ((ig s hs').norm.const_mul (Real.exp (-α*s)))
      (mf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => bd s hs' x)
  · have sm := (mf.norm.stronglyMeasurable.integral_prod_left' : StronglyMeasurable
      fun s => ∫ x, ‖rayIntegrand ν ℓ α G (x, s).1 (x, s).2‖ ∂μ)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hα).mul_const (∫ x, ‖G x‖ ∂μ))
      sm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    have hs' : (0:ℝ) ≤ s := le_of_lt hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← nm s hs',
      ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((ig s hs').norm.const_mul _) (Eventually.of_forall fun x => bd s hs' x)

theorem cell_integrable_Ioc {g : ℝ → ℝ} (h : Integrable g cellLaw) : IntegrableOn g (Ioc 0 1) := by
  have : IntegrableOn g (Ico 0 1) := h
  exact ((integrableOn_Icc_iff_integrableOn_Ico (f:=g) (a:=0) (b:=1)).2 this).mono_set Ioc_subset_Icc_self

include p in
/-- **Almost every fiber is admissible**: nongrazing, `G(·,k)∈L¹`, and the wall return
of the ray integrand integrable. -/
theorem ray_fiber_ae {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) {G : PacketPoint → ℝ}
    (hm : Measurable G) (hi : Integrable G μ) :
    ∀ᵐ w ∂waveLaw, Real.sin (normalAngle w.1)≠0 ∧
      IntegrableOn (fun Y => G (Y,((normalAngle w.1:ℝ):WaveCircle),w.2.1,w.2.2)) (Ioc 0 1) ∧
      IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn (normalAngle w.1) w.2.1 w.2.2)) (Ioi 0) := by
  have A := (ray_integrand_prod p hl hα hm hi).prod_right_ae
  have B := (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (waveLaw.prod cellLaw)
    (cellLaw.prod waveLaw)).quasiMeasurePreserving.ae A
  have C := Measure.ae_ae_of_ae_prod B
  have D := hi.prod_left_ae
  filter_upwards [exit_wave_regular, C, D] with w hk hC hD
  have ew : ∀ X : ℝ, ((X,w):PacketPoint)=(X,((normalAngle w.1:ℝ):WaveCircle),w.2.1,w.2.2) := by
    intro X; rw [normal_angle_coe]
  haveI : (ae cellLaw).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have hI : ∀ᵐ X ∂cellLaw, X ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  obtain ⟨X, hX1, hX2⟩ := (hC.and hI).exists
  refine ⟨hk, ?_, return_integrable p hl hk (Ico_subset_Icc_self hX2) ?_⟩
  · have := cell_integrable_Ioc hD
    simpa only [ew] using this
  · have : Integrable (fun s => rayIntegrand ν ℓ α G (X,w) s) P := hX1
    rw [ew] at this; exact this

end
end SlabHeat3D
