import SlabHeat3D.PhysicalPairRows
import SlabHeat3D.SitePartitionGraph
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

open MeasureTheory
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "S" => Site n M
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

variable (A : Finset α) (c : α → Bool) (b : PairBlock p)

def twoPointCost (ν : ℝ) :=
  (1+1/ν)^2+forceGapCost ν*((ν^4)^2+ν^4)*(1+1/ν)^2

private theorem pair_reference :
    ‖energyOp (pairCov p H H A c b)‖≤(1+1/ν)^2 := by
  by_cases h : (b.val.val ∩ A).Nonempty ∧ (b.val.val\A).Nonempty
  · have e : pairCov p H H A c b=fun i j =>
        (siteMoment H (c (firstPair p b)) (c (lastPair p b)) i j:ℂ) := by
      funext i j
      simp only [pairCov,if_pos h,sub_zero,siteMoment]
    rw [e]
    exact site_reference_op hν he hs _ _
  · have e : pairCov p H H A c b=fun _ _ => 0 := by
      funext i j
      simp only [pairCov,if_neg h,sub_self,Complex.ofReal_zero]
    rw [e]
    exact op_zero.trans (sq_nonneg _)

private theorem pair_gap :
    ‖energyOp (pairCov p G H A c b-pairCov p H H A c b)‖≤
      forceGapCost ν*ε^2*(1+1/ν)^2 := by
  have e : pairCov p G H A c b-pairCov p H H A c b=
      fun i j => ((siteMoment G (c (firstPair p b)) (c (lastPair p b)) i j-
        siteMoment H (c (firstPair p b)) (c (lastPair p b)) i j:ℝ):ℂ) := by
    funext i j
    simp only [Pi.sub_apply,pairCov,siteMoment,Complex.ofReal_sub]
    ring
  rw [e]
  exact site_gap_op hν he hs _ _

/-- Internal pairs have zero reference edge, mixed pairs have the
harmonic edge. In either case the difference is the same Δ. -/
theorem pair_cov_comparison :
    ‖energyOp (pairCov p H H A c b)‖≤twoPointCost ν ∧
    ‖energyOp (pairCov p G H A c b)‖≤twoPointCost ν ∧
    ‖energyOp (pairCov p G H A c b-pairCov p H H A c b)‖≤ε*twoPointCost ν := by
  have j := force_gap_cost_nonneg hν
  have u := pair_reference (n:=n) (M:=M) p hν he hs A c b
  have v := pair_gap (n:=n) (M:=M) p hν he hs A c b
  have e : ε≤ν^4 := by linarith
  have a : ε^2≤(ν^4)^2+ν^4 :=
    (pow_le_pow_left₀ he e 2).trans (le_add_of_nonneg_right (by positivity))
  have f : ε≤(ν^4)^2+ν^4 := e.trans (le_add_of_nonneg_left (sq_nonneg _))
  have d := op_add_bound u v
  simp only [Pi.sub_apply] at d
  have eq : (fun i k => pairCov p H H A c b i k+
      (pairCov p G H A c b i k-pairCov p H H A c b i k))=pairCov p G H A c b := by
    funext i k
    ring
  rw [eq] at d
  unfold twoPointCost
  refine ⟨u.trans (le_add_of_nonneg_right (by positivity)),d.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a j)
      (sq_nonneg _))),v.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f j) (sq_nonneg (1+1/ν))) he
  nlinarith only [h,mul_nonneg he (sq_nonneg (1+1/ν))]

variable (R : α → Site n M → Site n M → ℂ) {L : ℝ}
local notation "P" => fun (μ : Measure (Phase n M)) => sumPairMatrix p (pairEntry p μ H A c R) b

theorem contracted_pair_comparison (r : ∀ i,‖energyOp (R i)‖≤L) :
    ‖energyOp ((P) H)‖≤L*(twoPointCost ν*L) ∧
    ‖energyOp ((P) G)‖≤L*(twoPointCost ν*L) ∧
    ‖energyOp ((P) G-(P) H)‖≤ε*(L*(twoPointCost ν*L)) := by
  obtain ⟨u,v,d⟩ := pair_cov_comparison (n:=n) (M:=M) p hν he hs A c b
  have a := r (firstPair p b)
  have t := r (lastPair p b)
  refine ⟨op_pair a t u,op_pair a t v,?_⟩
  have e : (P) G-(P) H=fun i j => ∑ y : S × S,
      (R (firstPair p b) i y.1*R (lastPair p b) j y.2)*
        (pairCov p G H A c b-pairCov p H H A c b) y.1 y.2 := by
    funext i j
    simp only [Pi.sub_apply,sumPairMatrix,pairEntry,mul_sub,sum_sub_distrib]
  rw [e]
  exact (op_pair a t d).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
