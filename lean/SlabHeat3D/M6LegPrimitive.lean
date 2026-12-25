import SlabHeat3D.M6RayFiber

/-! # M6, R27 §4: first leg plus a wall term is a fiber primitive

On a nongrazing fiber, `u(X)=∫_0^{s_0(X)}e^{-αs}G(\text{leg}_s)ds+e^{-αs_0(X)}B` with a constant
`B` satisfies `u(X)=u(0)+∫_0^X(ℓ/v)(G-αu)`. Here `s_0(X)` is the time of the first wall hit.
Both the ray integral and the free stationary state have this form.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology
set_option maxHeartbeats 1200000

variable {ν : ℝ} (p : 0<ν)

/-- The first-leg integral. -/
def legInt (ν ℓ α : ℝ) (G : PacketPoint → ℝ) (k X : ℝ) (y z : WaveCircle) : ℝ :=
  ∫ s in Ioc 0 (fiberHit ν ℓ k X y z), Real.exp (-α*s)*G (firstSpan (firstWall false k)
    (fiberSpan k X-fiberTravel ν k y z*(s/ℓ)),(k:WaveCircle),y,z)

include p in
theorem leg_closed_pos {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : 0<Real.sin k) (hX : X ∈ Icc (0:ℝ) 1) (B : ℝ) :
    legInt ν ℓ α G k X y z+Real.exp (-α*fiberHit ν ℓ k X y z)*B=
      expPrim (α*ℓ/fiberTravel ν k y z) (ℓ/fiberTravel ν k y z) B
        (fun Y => G (Y,(k:WaveCircle),y,z)) X := by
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
  unfold legInt expPrim
  rw [← eτ, eL, eH, leg_back_integral hq hX.1]
  have ex : ∀ Y, Real.exp (-(α/(τ/ℓ))*(X-Y))=Real.exp (-(α*ℓ/τ)*X)*Real.exp ((α*ℓ/τ)*Y) := by
    intro Y; rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [ex, mul_assoc, integral_const_mul]
  rw [show Real.exp (-α*(X/(τ/ℓ)))=Real.exp (-(α*ℓ/τ)*X) by congr 1; field_simp]
  rw [inv_div]; ring

include p in
theorem leg_closed_neg {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k<0) (hX : X ∈ Icc (0:ℝ) 1)
    (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1)) (B : ℝ) :
    legInt ν ℓ α G k X y z+Real.exp (-α*fiberHit ν ℓ k X y z)*B=
      expPrim (-(α*ℓ/fiberTravel ν k y z)) (-(ℓ/fiberTravel ν k y z))
        (Real.exp (-(α*ℓ/fiberTravel ν k y z))*B+(ℓ/fiberTravel ν k y z)*∫ Y in Ioc 0 1,
          Real.exp (-(α*ℓ/fiberTravel ν k y z)*Y)*G (Y,(k:WaveCircle),y,z))
        (fun Y => G (Y,(k:WaveCircle),y,z)) X := by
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
  unfold legInt expPrim
  rw [← eτ, eL, eH, leg_fwd_integral hq hX.2]
  have ex : ∀ Y, Real.exp (-(α/(τ/ℓ))*(Y-X))=Real.exp ((α*ℓ/τ)*X)*Real.exp (-(α*ℓ/τ)*Y) := by
    intro Y; rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [ex, mul_assoc, integral_const_mul]
  rw [show Real.exp (-α*((1-X)/(τ/ℓ)))=Real.exp ((α*ℓ/τ)*X)*Real.exp (-(α*ℓ/τ)) by
    rw [← Real.exp_add]; congr 1; field_simp; ring]
  rw [ioc_complement (exp_mul_integrable hG _ le_rfl) hX]
  simp only [neg_mul, neg_neg, inv_div]; ring

include p in
/-- **First leg plus a wall term is a fiber primitive.** -/
theorem leg_primitive {ℓ α k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0) (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (B : ℝ) {u : ℝ → ℝ}
    (hu : ∀ X ∈ Icc (0:ℝ) 1, u X=legInt ν ℓ α G k X y z+Real.exp (-α*fiberHit ν ℓ k X y z)*B) :
    IntegrableOn (fun Y => ℓ/normalVelocity ν ((k:WaveCircle),y,z)*
      (G (Y,(k:WaveCircle),y,z)-α*u Y)) (Ioc 0 1) ∧
    ∀ X ∈ Icc (0:ℝ) 1, u X=u 0+
      ∫ Y in Ioc 0 X, ℓ/normalVelocity ν ((k:WaveCircle),y,z)*(G (Y,(k:WaveCircle),y,z)-α*u Y) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  set τ := fiberTravel ν k y z with eτ
  set v := normalVelocity ν ((k:WaveCircle),y,z)
  let g := fun Y => G (Y,(k:WaveCircle),y,z)
  rcases lt_or_gt_of_ne hk with hn|hpos
  · have hv : v=-τ := by rw [eτ, travel_neg_sin hn]; ring
    let c := -(α*ℓ/τ)
    let κ := -(ℓ/τ)
    let B' := Real.exp (-(α*ℓ/τ))*B+(ℓ/τ)*∫ Y in Ioc 0 1, Real.exp (-(α*ℓ/τ)*Y)*g Y
    have eu : ∀ X ∈ Icc (0:ℝ) 1, u X=expPrim c κ B' g X := fun X hX => by
      rw [hu X hX, leg_closed_neg p hl hn hX hG]
    obtain ⟨i, e⟩ := exp_prim_state (c:=c) (κ:=κ) (B:=B') hG
    have ed : ∀ Y ∈ Ioc (0:ℝ) 1, κ*g Y-c*expPrim c κ B' g Y=ℓ/v*(g Y-α*u Y) := by
      intro Y hY; rw [eu Y (Ioc_subset_Icc_self hY), hv]; simp only [c, κ]
      field_simp; ring
    refine ⟨IntegrableOn.congr_fun i ed measurableSet_Ioc, fun X hX => ?_⟩
    rw [eu X hX, eu 0 ⟨le_rfl, zero_le_one⟩, e X hX,
      setIntegral_congr_fun measurableSet_Ioc (fun Y hY => ed Y (Ioc_subset_Ioc_right hX.2 hY))]
  · have hv : v=τ := (travel_pos_sin hpos).symm
    let c := α*ℓ/τ
    let κ := ℓ/τ
    have eu : ∀ X ∈ Icc (0:ℝ) 1, u X=expPrim c κ B g X := fun X hX => by
      rw [hu X hX, leg_closed_pos p hl hpos hX]
    obtain ⟨i, e⟩ := exp_prim_state (c:=c) (κ:=κ) (B:=B) hG
    have ed : ∀ Y ∈ Ioc (0:ℝ) 1, κ*g Y-c*expPrim c κ B g Y=ℓ/v*(g Y-α*u Y) := by
      intro Y hY; rw [eu Y (Ioc_subset_Icc_self hY), hv]; simp only [c, κ]
      field_simp
    refine ⟨IntegrableOn.congr_fun i ed measurableSet_Ioc, fun X hX => ?_⟩
    rw [eu X hX, eu 0 ⟨le_rfl, zero_le_one⟩, e X hX,
      setIntegral_congr_fun measurableSet_Ioc (fun Y hY => ed Y (Ioc_subset_Ioc_right hX.2 hY))]

include p in
/-- The ray integral in first-hit form. -/
theorem ray_int_split {ℓ α X k : ℝ} {y z : WaveCircle} {G : PacketPoint → ℝ} (hl : 0<ℓ)
    (hk : Real.sin k≠0) (hX : X ∈ Icc (0:ℝ) 1)
    (hG : IntegrableOn (fun Y => G (Y,(k:WaveCircle),y,z)) (Ioc 0 1))
    (h2 : IntegrableOn (rayIntegrand ν ℓ α G (fiberReturn k y z)) (Ioi 0)) :
    rayInt ν ℓ α G (X,(k:WaveCircle),y,z)=legInt ν ℓ α G k X y z+
      Real.exp (-α*fiberHit ν ℓ k X y z)*(fiberRefl ν k y z*rayInt ν ℓ α G (fiberReturn k y z)) := by
  have hd := limit_mass_positive p y z
  have hτ : 0<fiberTravel ν k y z := normal_travel_pos hd hk
  have hq : 0<fiberTravel ν k y z/ℓ := div_pos hτ hl
  have h1 : IntegrableOn (fun s => Real.exp (-α*s)*G (firstSpan (firstWall false k)
      (fiberSpan k X-fiberTravel ν k y z*(s/ℓ)),(k:WaveCircle),y,z)) (Ioc 0 (fiberHit ν ℓ k X y z)) := by
    rcases lt_or_gt_of_ne hk with hn|hpos
    · have hw := wall_neg_sin hn
      have := leg_fwd_integrable (α:=α) hq hX hG
      have eH : fiberHit ν ℓ k X y z=(1-X)/(fiberTravel ν k y z/ℓ) := by
        simp only [fiberHit, fiberSpan, hw, firstSpan, ↓reduceIte]; field_simp
      rw [eH]; refine this.congr_fun (fun s _ => ?_) measurableSet_Ioc
      simp only [fiberSpan, hw, firstSpan, ↓reduceIte]; congr 3; ring
    · have hw := wall_pos_sin hpos
      have := leg_back_integrable (α:=α) hq hX hG
      have eH : fiberHit ν ℓ k X y z=X/(fiberTravel ν k y z/ℓ) := by
        simp only [fiberHit, fiberSpan, hw, firstSpan, Bool.false_eq_true, ↓reduceIte]; field_simp
      rw [eH]; refine this.congr_fun (fun s _ => ?_) measurableSet_Ioc
      simp only [fiberSpan, hw, firstSpan, Bool.false_eq_true, ↓reduceIte]; congr 3; ring
  rw [(ray_split p hl hk hX h1 h2).2, legInt]; ring

end
end SlabHeat3D
