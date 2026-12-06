import SlabHeat3D.WickCovariance
import SlabHeat3D.HarmonicVertexCumulant
import SlabHeat3D.GibbsDegreeParity
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]

variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "G" => gibbs n M ν g ε
local notation "H" => referenceGibbs U

variable (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x

/-- Simultaneous sign reversal acts on every summand of the cumulant
with the same sign, since the partition covers all occurrences. -/
theorem gibbs_linear_odd (b : Finset α) (odd : Odd b.card) :
    jointCumulant G Y b=0 := by
  have sign (t : Finset α) :
      (-1:ℝ)^t.card*labelMoment G Y t=labelMoment G Y t := by
    have q := (physical_gibbs_global_sign (n:=n) (M:=M) ν g ε).hasLaw.integral_comp
      (linear_label_growth F t).1.continuous.aestronglyMeasurable
    change (∫ x,∏ i ∈ t,F i (-x) ∂G)=labelMoment G Y t at q
    have e (x : Phase n M) : (∏ i ∈ t,F i (-x))=(-1:ℝ)^t.card*∏ i ∈ t,F i x := by
      simp only [map_neg,←neg_one_mul (F _ x),prod_mul_distrib,prod_const]
    simp_rw [e,integral_const_mul] at q
    exact q
  unfold jointCumulant partitionCumulant
  apply sum_eq_zero
  intro p _
  have d : (∏ t ∈ p.parts,labelMoment G Y t)=
      ∏ t ∈ p.parts,((-1:ℝ)^t.card*labelMoment G Y t) :=
    prod_congr rfl (fun t _ => (sign t).symm)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,p.sum_card_parts,odd.neg_one_pow] at d
  exact mul_eq_zero_of_right _ (by linarith)

variable [Fintype α]

theorem harmonic_nonpair_zero (b : Finset α) (hb : b.Nonempty) (c : b.card≠2) :
    jointCumulant H Y b=0 := by
  obtain ⟨i,hi⟩ := hb
  rw [harmonic_linear_cumulant hν hg he hs F hi,connectedLegs,card_erase_of_mem hi,
    if_neg (by omega)]

/-- R14 (120), measuring the two harmonic Wick products in the
original interacting Gibbs law. No parity assumption on either slot. -/
theorem gibbs_wick_partitions (A s : Finset α) :
    wickCovariance G H Y A s=
      ∑ p ∈ joinedEven A s,∏ b ∈ p.parts,wickBlock G H Y A b := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  exact wick_even_expansion G H Y
    (fun b => (physical_temperate_integrable hν hg he (linear_label_growth F b)).1)
    (gibbs_linear_odd F) (harmonic_nonpair_zero hν hg he hs F) A s

/-- Use exactly the same partition set for the reference term of
(120), so the two graph sums can be subtracted term by term. -/
theorem harmonic_wick_partitions (A s : Finset α) :
    wickCovariance H H Y A s=
      ∑ p ∈ joinedEven A s,∏ b ∈ p.parts,wickBlock H H Y A b := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  apply wick_even_expansion H H Y
    (fun b => harmonic_integrable hν hg he hs (linear_label_growth F b)) _
    (harmonic_nonpair_zero hν hg he hs F)
  intro b hb
  obtain ⟨k,hk⟩ := hb
  exact harmonic_nonpair_zero hν hg he hs F b (card_pos.mp (by omega)) (by omega)

end
end SlabHeat3D
