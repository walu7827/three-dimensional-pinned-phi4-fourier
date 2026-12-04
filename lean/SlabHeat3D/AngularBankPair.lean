import SlabHeat3D.BandFrequencyChange
import SlabHeat3D.ModeSlitDensity
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem upper_root_negative (θ : ℝ) : upperRoot (-θ)=lowerRoot θ := by
  apply Complex.ext <;> simp [upperRoot,lowerRoot]

theorem lower_minus_upper (θ : ℝ) :
    lowerRoot θ-upperRoot θ= -2*I*(Real.sin θ:ℂ) := by
  apply Complex.ext <;> simp [lowerRoot,upperRoot,-Complex.ofReal_sin]
  ring

/-- The angular factor in (34) applied to the intact kernel. On the unit
circle lowerRoot is the inverse of upperRoot, so this difference cancels
the universal factor in (33) without dividing by sin at the edges. -/
def angularTerm (g : ℝ → ℂ → ℂ) (t ω y θ : ℝ) :=
  Complex.exp (verticalPoint 0 y*t)*
    ((lowerRoot θ-upperRoot θ)*g y (upperRoot θ))/(2*(ω:ℂ)^2)

private theorem angular_pair_algebra (g : ℝ → ℂ → ℂ) (t ω θ : ℝ) :
    (Real.sin θ/ω) •
      ((-Complex.exp (verticalPoint 0 ω*t)*(g ω (lowerRoot θ)-g ω (upperRoot θ))/verticalPoint 0 ω)+
       (-Complex.exp (verticalPoint 0 (-ω)*t)*(g (-ω) (upperRoot θ)-g (-ω) (lowerRoot θ))/verticalPoint 0 (-ω)))=
    (angularTerm g t ω ω θ+angularTerm g t ω (-ω) θ)+
      (angularTerm g t ω ω (-θ)+angularTerm g t ω (-ω) (-θ)) := by
  have den : (verticalPoint 0 ω)⁻¹= -I/(ω:ℂ) := by
    rw [vertical_point_parts,Complex.ofReal_zero,zero_add,mul_inv,Complex.inv_I,div_eq_mul_inv,mul_comm]
  have neg : verticalPoint 0 (-ω)= -verticalPoint 0 ω := by simp [vertical_point_parts]
  rw [Complex.real_smul,Complex.ofReal_div]
  simp only [angularTerm,lower_minus_upper,Real.sin_neg,Complex.ofReal_neg]
  simp only [upper_root_negative,neg,div_eq_mul_inv,inv_neg,den]
  ring

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def modeCircleDensity (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ : ℝ) :=
  let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
  let g := fun y ρ => finiteMirrorGreen hν hε hs n M k (verticalPoint 0 y) ρ i j J
  angularTerm g t ω ω θ+angularTerm g t ω (-ω) θ

theorem physical_angular_pair (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ : ℝ)
    (hθ : θ∈Icc 0 Real.pi) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    let f := modeSlitDensity hν hε hs k i j J t
    (Real.sin θ/ω) • (f ω+f (-ω))=
      modeCircleDensity hν hε hs k i j J t θ+modeCircleDensity hν hε hs k i j J t (-θ) := by
  intro ω f
  let d := slabBulkMass hν hε hs n M k
  let g := fun y ρ => finiteMirrorGreen hν hε hs n M k (verticalPoint 0 y) ρ i j J
  have dp : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε le_rfl hs k).1
  have wp : 0<ω := band_frequency_pos dp θ
  have even : bandFrequency d (-θ)=ω := by simp [bandFrequency,ω,d]
  change _=(angularTerm g t ω ω θ+angularTerm g t ω (-ω) θ)+
    (angularTerm g t (bandFrequency d (-θ)) (bandFrequency d (-θ)) (-θ)+
      angularTerm g t (bandFrequency d (-θ)) (-bandFrequency d (-θ)) (-θ))
  rw [even]
  by_cases zero : Real.sin θ=0
  · simp [angularTerm,lower_minus_upper,zero]
  have sq : ω^2=d+2-2*Real.cos θ := band_frequency_sq dp θ
  have cos : |Real.cos θ|<1 := abs_lt.mpr (by
    constructor <;> nlinarith only [Real.sin_sq_add_cos_sq θ,sq_pos_of_ne_zero zero])
  have bank (x y : ℝ) (eq : y^2=ω^2) :
      finiteModeBank hν hε hs k i j J x y=
      g y (if 0<x*y then lowerRoot θ else upperRoot θ) := by
    have lo : d<y^2 := by linarith [(abs_lt.mp cos).2]
    have hi : y^2<d+4 := by linarith [(abs_lt.mp cos).1]
    have a : bandAngle d y=θ := by
      rw [bandAngle,show (d+2-y^2)/2=Real.cos θ by linarith,Real.arccos_cos hθ.1 hθ.2]
    unfold finiteModeBank
    dsimp only
    rw [if_neg (show ¬(y^2<d ∨ d+4<y^2) by grind),
      if_neg (show ¬(y^2=d ∨ y^2=d+4) by grind),a]
  change (Real.sin θ/ω) • (modeSlitDensity hν hε hs k i j J t ω+modeSlitDensity hν hε hs k i j J t (-ω))=_
  unfold modeSlitDensity signedBankDensity
  rw [bank 1 ω rfl,bank (-1) ω rfl,bank 1 (-ω) (neg_sq ω),bank (-1) (-ω) (neg_sq ω)]
  simpa only [one_mul,neg_one_mul,neg_neg,if_pos wp,if_neg (not_lt.mpr (neg_nonpos.mpr wp.le))]
    using angular_pair_algebra g t ω θ

end
end SlabHeat3D
