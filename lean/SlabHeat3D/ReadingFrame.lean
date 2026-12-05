import SlabHeat3D.NewLegCovariance
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


def readingScale (ν : ℝ) := Real.sqrt (1+1/ν^2)

theorem reading_scale_pos (ν : ℝ) : 0<readingScale ν := by
  unfold readingScale; positivity

theorem reading_scale_sq (ν : ℝ) : readingScale ν ^ 2=1+1/ν^2 :=
  Real.sq_sqrt (by positivity)

theorem momentum_row_dot (B : Mat) (i : I) (v : J → ℝ) :
    siteReadingRow B true i ⬝ᵥ v=v (.inr i) := by
  simp [dotProduct,siteReadingRow,chartEntry,Fintype.sum_sum_type,ite_mul]

theorem site_analysis (p : Bool) (v : J → ℝ) :
    legMass (fun i => siteReadingRow U⁻¹ p i ⬝ᵥ v)≤readingScale ν ^ 2*legMass v := by
  rw [reading_scale_sq,add_mul,one_mul]
  cases p with
  | false =>
    simp_rw [position_site_row]
    exact (physical_position_analysis hν hg he hs v).trans
      (le_add_of_nonneg_left (leg_mass_nonneg _))
  | true =>
    simp_rw [momentum_row_dot]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (leg_mass_nonneg _)))
    unfold legMass
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (by positivity)

theorem timed_analysis {h : ℝ} (hp : 0≤h) (p : Bool) :
    ArrayOperatorBound (readingRowAt U h p) (readingScale ν) := by
  intro v
  have eq (i : I) : readingRowAt U h p i ⬝ᵥ v=
      siteReadingRow U⁻¹ p i ⬝ᵥ oneCoefficientFlow U h v := by
    rw [show readingRowAt U h p i=oneStateFlow U h (siteReadingRow U⁻¹ p i)
      from funext (reading_row_state _ _ _ _),dotProduct_comm,←coefficient_state_flow_duality,
      dotProduct_comm]
  change legMass (fun i => readingRowAt U h p i ⬝ᵥ v)≤readingScale ν ^ 2*legMass v
  simp_rw [eq]
  exact (site_analysis hν hg he hs p _).trans
    (mul_le_mul_of_nonneg_left (physical_one_coefficient_mass hν hg he hs v hp) (sq_nonneg _))

theorem front_synthesis {t : ℝ} (ht : 0≤t) :
    ArrayOperatorBound (fun x i => initialReading U t i x) (readingScale ν) := by
  intro v
  have b := (physical_one_coefficient_mass hν hg he hs
    (∑ i,v i • energyPositionRow U⁻¹ i) ht).trans (physical_position_synthesis hν hg he hs v)
  rw [map_sum] at b
  rw [reading_scale_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 1/ν^2≤1+1/ν^2 by linarith)
    (leg_mass_nonneg v))
  simpa only [initialReading,legMass,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    using b

theorem initial_reading_mass {t : ℝ} (ht : 0≤t) (i : I) :
    legMass (initialReading U t i)≤readingScale ν ^ 2 := by
  rw [reading_scale_sq]
  exact ((physical_one_coefficient_mass hν hg he hs _ ht).trans
    (physical_position_length hν hg he hs i)).trans (by linarith)

end
end SlabHeat3D
