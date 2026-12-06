import SlabHeat3D.FaceTriangleSwap
import SlabHeat3D.FacePrefix
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

def faceTimeRead (p : 0<ν) (ℓ : ℝ) (y : ℝ → H) (h : ℝ) :=
  ∫ b in Ioc 0 (ℓ*h),responsePair (faceDrive p ℓ (ℓ*h-b)) (y b)

private theorem reflected_window (hl : 0<ℓ) (hd : 0<δ)
    (F : ℝ → ℝ → ℂ) (w : ℝ → ℂ) :
    (∫ h in Ioc δ B,w h*(∫ r in Ioc 0 (ℓ*h),F r (ℓ*h-r)))=
      ∫ h in Ioc δ B,w h*(∫ b in Ioc 0 (ℓ*h),F (ℓ*h-b) b) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  have pos := (mul_pos hl (hd.trans hh.1)).le
  have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=ℓ*h)
    (fun b => F (ℓ*h-b) b) (ℓ*h)
  simp only [sub_sub_cancel,sub_self,sub_zero,intervalIntegral.integral_of_le pos] at e
  rw [e]

private theorem both_orders (hl : 0<ℓ) (hd : 0<δ) {w : ℝ → ℂ} (cw : Continuous w)
    (F : ℝ → ℝ → ℂ) (m : Measurable (Function.uncurry F)) {C : ℝ} (cp : 0≤C)
    (t : ∀ r b,r ∈ Icc 0 (ℓ*B) → b ∈ Icc 0 (ℓ*B) → ‖F r b‖≤C) :
    let R := fun h => w h*(∫ b in Ioc 0 (ℓ*h),F (ℓ*h-b) b)
    IntegrableOn R (Ioc δ B) ∧
    ((∫ r in Ioc 0 (ℓ*B),∫ h in Ioc δ B,w h*(if r≤ℓ*h then F r (ℓ*h-r) else 0))=
      ∫ h in Ioc δ B,R h) ∧
    ((∫ b in Ioc 0 (ℓ*B),∫ h in Ioc δ B,w h*(if b≤ℓ*h then F (ℓ*h-b) b else 0))=
      ∫ h in Ioc δ B,R h) := by
  have a := face_triangle_swap (δ:=δ) (B:=B) (F:=F) hl cw m cp t
  have d := face_triangle_swap (δ:=δ) (B:=B) (F:=fun b r => F r b) hl cw
    (m.comp measurable_swap) cp (fun b r hb hr => t r b hr hb)
  exact ⟨d.1,a.2.trans (reflected_window (B:=B) hl hd F w),d.2⟩

/-- The two orders in R12 §6 and R13 (117), with the same physical clock. -/
theorem face_time_window (p : 0<ν) (hl : 0<ℓ) (hd : 0<δ) (B : ℝ)
    {y : ℝ → H} (c : Continuous y) {w : ℝ → ℂ} (cw : Continuous w) :
    IntegrableOn (fun h => w h*faceTimeRead p ℓ y h) (Ioc δ B) ∧
    ((∫ r in Ioc 0 (ℓ*B),∫ h in Ioc δ B,w h*
      (if r≤ℓ*h then responsePair (faceDrive p ℓ r) (y (ℓ*h-r)) else 0))=
      ∫ h in Ioc δ B,w h*faceTimeRead p ℓ y h) ∧
    ((∫ b in Ioc 0 (ℓ*B),∫ h in Ioc δ B,w h*
      (if b≤ℓ*h then responsePair (faceDrive p ℓ (ℓ*h-b)) (y b) else 0))=
      ∫ h in Ioc δ B,w h*faceTimeRead p ℓ y h) := by
  let F := fun r b => responsePair (faceDrive p ℓ r) (y b)
  have m : Measurable (Function.uncurry F) :=
    (response_pair_cont.comp_stronglyMeasurable
      (((face_drive_meas p ℓ).comp_measurable measurable_fst).prodMk
        (c.comp continuous_snd).stronglyMeasurable)).measurable
  obtain ⟨R,v⟩ := (isCompact_Icc (a:=0) (b:=ℓ*B)).exists_bound_of_continuousOn c.continuousOn
  let C := ‖jointCollision p‖*(1/2)*|R|
  have cp : 0≤C := by unfold C; positivity
  have t (r b : ℝ) (_ : r ∈ Icc 0 (ℓ*B)) (u : b ∈ Icc 0 (ℓ*B)) : ‖F r b‖≤C :=
    (response_pair_bound (faceDrive p ℓ r) (y b)).trans (mul_le_mul (face_drive_bound p ℓ r)
      ((v b u).trans (le_abs_self R)) (norm_nonneg _) (show 0≤‖jointCollision p‖*(1/2) by positivity))
  exact both_orders (B:=B) hl hd cw F m cp t

/-- Exact fixed-board reduction of the second term of ResponseReturn.
The minus sign and ε² N are still outside this integral. -/
theorem face_fixed_triangle (p : 0<ν) (hl : 0<ℓ) (n : ℕ) (hz : 0≤z) (hd : 0<δ)
    (hB : δ≤B) {Z y v : ℝ → H} (c : Continuous Z) (k : ∃ C : ℝ,0≤C ∧ ∀ η,‖Z η‖≤C)
    (action : ∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (Z η))
    (o : y 0=0) (cy : Continuous y) (d : Continuous v)
    (g : ∀ b,0≤b → HasDerivWithinAt y (v b) (Ici 0) b) :
    (∫ η,faceAngularDensity n z δ B η*responseTransform ℓ B η v (Z η))=
      ∫ h in Ioc δ B,tentSlope ℓ (z*n) h*faceTimeRead p ℓ y h := by
  rw [face_response_clock p hl n hz hd hB c k action d]
  refine Eq.trans ?_ (face_time_window p hl hd B cy (tent_slope_cont ℓ (z*n))).2.1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact face_tail_prefix hl _ _ _ o cy.continuousOn d g _ hr.1.le

end
end SlabHeat3D
