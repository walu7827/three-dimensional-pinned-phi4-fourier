import SlabHeat3D.SlotCoverage
import SlabHeat3D.SlotEstimates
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

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹
local notation "R" => raiseCost ν (d+1)

/-- Test the whole downward block (t=0), or its discrepancy from
the factorial adjoint (t=1). The upper grade is tested only on the image
of raising. No bound on the inverse of the upper metric is needed. -/
theorem physical_return_test (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {t D δ : ℝ} (hD : 0≤D) (hd : 0≤δ)
    (lower : ∀ a : SlotArray J (d+2), SlotSymmetric a → slotSize V a≤2*volumeNorm V (O U a).val)
    (low : ∀ a : SlotArray J (d+2), SlotSymmetric a →
      |t*(⟪(O U a).val,(O U (slotAdjoint A b)).val⟫_ℝ/V)-slotMetric V a (slotAdjoint A b)|≤
        D*slotSize V a*slotSize V (slotAdjoint A b))
    (high : ∀ a : SlotArray J (d+2), SlotSymmetric a →
      |slotGramError hν hg he U (slotRaise A a) b|≤δ*slotSize V (slotRaise A a)*slotSize V b) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w+(ε*t) • (O U (slotAdjoint A b)).val)≤
      2*(ε*(D*slotSize V (slotAdjoint A b)+δ*R*slotSize V b)) := by
  intro w
  have h := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).1
  have s : 0≤slotSize V b := Real.sqrt_nonneg _
  have r : 0≤R := Real.sqrt_nonneg _
  have u : 0≤slotSize V (slotAdjoint A b) := Real.sqrt_nonneg _
  refine slot_grade_test hν hg he U A h lower (z:=π₁ d w+(ε*t) • (O U (slotAdjoint A b)).val) ((Q d).add_mem
    (Submodule.starProjection_apply_mem _ _) ((Q d).smul_mem _ (O U (slotAdjoint A b)).property))
    (by positivity) ?_
  intro a ha
  let l := t*(⟪(O U a).val,(O U (slotAdjoint A b)).val⟫_ℝ/V)-slotMetric V a (slotAdjoint A b)
  let k := slotGramError hν hg he U (slotRaise A a) b
  have j : ⟪(O U a).val,π₁ d w+(ε*t) • (O U (slotAdjoint A b)).val⟫_ℝ/V=ε*(l-k) := by
    unfold w l k slotGramError
    rw [inner_add_right,real_inner_smul_right,slot_descent_pair hν hg he hn U A h a b hp e,
      slot_metric_adjoint A V ha hb]
    ring
  have z : |k|≤δ*(R*slotSize V a)*slotSize V b :=
    (high a ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (physical_raise_size hν hg he hs a) hd) s)
  rw [j,abs_mul,abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left ((abs_sub l k).trans (add_le_add (low a ha) z)) he).trans_eq (by ring)


end
end SlabHeat3D
