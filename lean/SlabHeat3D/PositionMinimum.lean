import SlabHeat3D.PositionLawGram
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M
local notation "Y" => gradeValue hν hg he
local notation "F" => gramDefect hν hg he
local notation "Conf" => Field n M
local notation "CP" => ParityPolynomial (Field n M)
local notation "μq" => slabPositions n M ν g ε

/-- All trials with a prescribed position top. There is no lower term
at degree one. No orthogonality constraint is imposed on a trial. -/
def FitsPositionTop (U : Matrix I I ℝ) :
    (k : ℕ) → SlotArray J (k+1) → (Conf → ℝ) → Prop
  | 0,a,f => f=positionTop U a
  | k+1,a,f => CP k (fun q => positionTop U a q-f q)

theorem normal_fits_top {U : Matrix I I ℝ} {a : SlotArray J (d+1)} {f : Conf → ℝ}
    (p : PositionNormal ν g ε U d a f) : FitsPositionTop U d a f := by
  cases d with
  | zero => exact p
  | succ k => exact (show _ ∧ _ from p).1

include hν hg he in
theorem position_polynomial_integrable {f : Conf → ℝ} (p : CP d f) : Integrable f μq := by
  have t := parity_pullback p (ContinuousLinearMap.fst ℝ Conf Conf)
  exact ((original_position_projection hν hg he).integrable_comp
    p.temperate.1.continuous.aestronglyMeasurable).mp
      (physical_temperate_integrable hν hg he t.temperate).1

include hν hg he in
theorem position_trial_square {U : Matrix I I ℝ} {a : SlotArray J (d+1)} {f r : Conf → ℝ}
    (p : PositionNormal ν g ε U d a f) (t : FitsPositionTop U d a r) :
    (∫ q,(r q)^2 ∂μq)=(∫ q,(f q)^2 ∂μq)+∫ q,(r q-f q)^2 ∂μq := by
  have hf := position_normal_degree U p
  cases d with
  | zero =>
    rw [FitsPositionTop] at t
    rw [PositionNormal] at p
    simp [t,p]
  | succ k =>
    rw [PositionNormal] at p
    rw [FitsPositionTop] at t
    have z : CP k (fun q => r q-f q) := by
      simpa only [sub_sub_sub_cancel_left] using p.1.sub t
    have i := position_polynomial_integrable hν hg he (hf.pow 2)
    have j := position_polynomial_integrable hν hg he (z.pow 2)
    have l := position_polynomial_integrable hν hg he (z.mul hf)
    have e : (fun q => r q^2)=fun q => (f q^2+(r q-f q)^2)+2*((r q-f q)*f q) := by
      funext q; ring
    have a : Integrable (fun q => f q^2+(r q-f q)^2) μq := i.add j
    rw [e,integral_add a (l.const_mul 2),integral_add i j,integral_const_mul,p.2 _ z,
      mul_zero,add_zero]

include hν hg he in
theorem position_trial_minimum {U : Matrix I I ℝ} {a : SlotArray J (d+1)} {f : Conf → ℝ}
    (p : PositionNormal ν g ε U d a f) :
    IsLeast {c : ℝ | ∃ r,FitsPositionTop U d a r ∧ c=(∫ q,(r q)^2 ∂μq)/V}
      ((∫ q,(f q)^2 ∂μq)/V) := by
  refine ⟨⟨f,normal_fits_top p,rfl⟩,?_⟩
  rintro _ ⟨r,t,rfl⟩
  rw [position_trial_square hν hg he p t]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) slab_volume_pos.le


end
end SlabHeat3D
