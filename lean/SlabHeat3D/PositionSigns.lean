import SlabHeat3D.PositionRestriction
import SlabHeat3D.ReplicaIntegration
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

private theorem zero_midpoint (ν g ε : ℝ) (q : Conf) :
    potential ν g ε q = replicaPotential (ν/Real.sqrt 2) (g/2) (ε/2) 0 q := by
  unfold replicaPotential
  simp only [edgeDifference,←Finset.mul_sum]
  rw [actual_edge_sum (fun i j => (q j-q i)^2)]
  unfold potential
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Pi.zero_apply]
  ring

include hν hg he in
/-- Sign averaging with an arbitrary nonnegative weight on the two squared
radii. In particular the weight need not have positive coefficients. -/
theorem gibbs_radial_pair (i j : I) (w : ℝ → ℝ → ℝ)
    (hw : ∀ a b : ℝ, 0≤w (a^2) (b^2))
    (hc : Continuous (fun q : Conf => q i*q j*w (q i^2) (q j^2))) :
    0≤∫ x : Ph,x.1 i*x.1 j*w (x.1 i^2) (x.1 j^2) ∂G := by
  rw [position_expectation hν hg he hc,slabPositions,
    integral_withDensity_eq_integral_toReal_smul (positionWeight_continuous ν g ε).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hp := positionPrefactor_pos (n:=n) (M:=M) hν hg he
  have hn (q : Conf) : 0≤positionWeight ν g ε q := mul_nonneg hp.le (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  let f := fun q : Conf => positionWeight ν g ε q*(q i*q j*w (q i^2) (q j^2))
  change 0≤∫ q, f q
  by_cases hi : Integrable f
  swap
  · rw [integral_undef hi]
  have hsum (r : Conf) : 0≤∑ t : I → ℤˣ, f (signedField t r) := by
    let ρ : Conf := fun a => |r a|
    let u : I → ℤˣ := fun a => if 0≤r a then 1 else -1
    have hu (a) : replicaSpin u a*ρ a=r a := by
      by_cases h : 0≤r a
      · simp [u,ρ,replicaSpin,h,abs_of_nonneg h]
      · simp [u,ρ,replicaSpin,h,abs_of_neg (lt_of_not_ge h)]
    have hh (t : I → ℤˣ) : signedField (t*u) ρ=signedField t r := by
      funext a
      change replicaSpin (t*u) a*ρ a=replicaSpin t a*r a
      rw [←hu a]
      simp [replicaSpin,mul_assoc]
    have h := original_replica_sign_nonneg (ν/Real.sqrt 2) (ε/2) (show 0≤g/2 by positivity)
      (0 : Conf) ρ (fun a => abs_nonneg _) i j
    have hρ := mul_nonneg hp.le (mul_nonneg (mul_nonneg (abs_nonneg (r i)) (abs_nonneg (r j))) (hw (ρ i) (ρ j)))
    apply (mul_nonneg hρ h).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    calc
      _=∑ t : I → ℤˣ, f (signedField t ρ) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [f,positionWeight]
        rw [zero_midpoint]
        simp only [signedField,mul_pow,replica_spin_sq,one_mul]
        dsimp only [ρ]
        ring
      _=∑ t : I → ℤˣ, f (signedField t r) := by
        rw [←Equiv.sum_comp (Equiv.mulRight u) (fun t => f (signedField t ρ))]
        change (∑ t : I → ℤˣ, f (signedField (t*u) ρ))=_
        simp_rw [hh]
  have hpos : 0 ≤ ∫ r : Conf,∑ t : I → ℤˣ, f (signedField t r) := integral_nonneg hsum
  have hint (t : I → ℤˣ) : Integrable (fun r => f (signedField t r)) :=
    (signedField_volume t).integrable_comp_of_integrable hi
  rw [integral_finset_sum _ (fun t _ => hint t)] at hpos
  have eq (t : I → ℤˣ) : (∫ r, f (signedField t r))=∫ r,f r := by
    have h := signedField_volume t
    have hm : AEStronglyMeasurable f (Measure.map (signedField t) volume) := by
      rw [h.map_eq]
      exact hi.aestronglyMeasurable
    rw [←integral_map h.measurable.aemeasurable hm,h.map_eq]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by exact_mod_cast Fintype.card_pos)


end
end SlabHeat3D
