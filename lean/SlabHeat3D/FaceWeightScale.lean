import SlabHeat3D.FaceWeight
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- The integrand displayed below R13 (117), with τ=y/α. -/
def faceWeightIntegrand (p : 0<ν) (ℓ α b y : ℝ) : H :=
  let τ := y/α
  if b≤τ then ((y*Real.exp (-y)/τ:ℝ):ℂ) • faceDrive p ℓ (τ-b) else 0

private theorem weight_change_point (p : 0<ν) (hl : 0<ℓ) {α : ℝ} (ha : 0<α)
    (b : ℝ) {h : ℝ} (hh : 0<h) :
    faceWeightTerm p ℓ α b h=
      (-(ℓ:ℂ)) • ((α*ℓ) • faceWeightIntegrand p ℓ α b (α*ℓ*h)) := by
  have t : α*ℓ*h/α=ℓ*h := by field_simp
  simp only [faceWeightTerm,faceWeightIntegrand,t]
  split
  · rw [←Complex.coe_smul,smul_smul,smul_smul,faceSlope,tentSlope]
    congr 1
    push_cast
    have a : (ℓ:ℂ)≠0 := by exact_mod_cast hl.ne'
    have d : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
    rw [neg_mul (α*ℓ:ℂ) (h:ℂ)]
    field_simp
  · simp

theorem face_weight_integrable (p : 0<ν) (hl : 0<ℓ) {α : ℝ} (ha : 0<α)
    (hd : 0<δ) (hB : δ≤B) (b : ℝ) :
    IntegrableOn (faceWeightIntegrand p ℓ α b) (Ioc (α*δ*ℓ) (α*B*ℓ)) := by
  have a := mul_pos ha hl
  rw [show α*δ*ℓ=α*ℓ*δ by ring,show α*B*ℓ=α*ℓ*B by ring,
    ←intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_le_mul_of_nonneg_left hB a.le),
    ←IntervalIntegrable.comp_mul_left_iff a.ne',mul_div_cancel_left₀ _ a.ne',
    mul_div_cancel_left₀ _ a.ne',intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
  have i : Integrable (faceWeightTerm p ℓ α b) (volume.restrict (Ioc δ B)) :=
    face_weight_term_integrable p ℓ α δ B b
  have l : -(ℓ:ℂ)≠0 := neg_ne_zero.mpr (by exact_mod_cast hl.ne')
  apply ((i.smul (-(ℓ:ℂ))⁻¹).smul (α*ℓ)⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  simp only [Pi.smul_apply,weight_change_point p hl ha b (hd.trans hh.1),
    inv_smul_smul₀ l,inv_smul_smul₀ a.ne']

theorem face_weight_formula (p : 0<ν) (hl : 0<ℓ) {α : ℝ} (ha : 0<α)
    (hd : 0<δ) (hB : δ≤B) (b : ℝ) :
    faceWeight p ℓ α δ B b=(-(ℓ:ℂ)) •
      ∫ y in Ioc (α*δ*ℓ) (α*B*ℓ),faceWeightIntegrand p ℓ α b y := by
  have a := mul_pos ha hl
  have t := intervalIntegral.integral_comp_mul_left (a:=δ) (b:=B)
    (faceWeightIntegrand p ℓ α b) a.ne'
  rw [intervalIntegral.integral_of_le hB,
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hB a.le)] at t
  rw [show α*δ*ℓ=α*ℓ*δ by ring,show α*B*ℓ=α*ℓ*B by ring]
  unfold faceWeight
  refine (integral_congr_ae (g:=fun h => (-(ℓ:ℂ)) •
    ((α*ℓ) • faceWeightIntegrand p ℓ α b (α*ℓ*h))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact weight_change_point p hl ha b (hd.trans hh.1)
  · rw [integral_smul,integral_smul,t,smul_smul,mul_inv_cancel₀ a.ne',one_smul]

end
end SlabHeat3D
