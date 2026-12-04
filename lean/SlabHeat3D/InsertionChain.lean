import SlabHeat3D.TangentIteration
import SlabHeat3D.InsertionDomain
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M

def chainSample (V : VType) (c : Field n M) (x : P → ℝ)
    (s : ℝ) (i j : I) (b d : BathPort M) (r : ℝ × ℝ) :=
  orderedChain V s r.1 r.2 i j b d*(x (r.1,i)^2-c i)*(x (r.2,j)^2-c j)

theorem chain_sample_cont (V : VType) (c : Field n M) {x : P → ℝ}
    (h : ∀ i, Continuous (fun r => x (r,i))) (s : ℝ) (i j : I) (b d : BathPort M) :
    Continuous (chainSample V c x s i j b d) :=
  (((((pp_continuous V (heatSite d) j).comp (continuous_const.sub continuous_snd)).mul
    ((qp_continuous V j i).comp (continuous_snd.sub continuous_fst))).mul
    ((qp_continuous V i (heatSite b)).comp continuous_fst)).mul
    (((h i).comp continuous_fst).pow 2 |>.sub continuous_const)).mul
    (((h j).comp continuous_snd).pow 2 |>.sub continuous_const)

def innerLeg (V : VType) (a : ℝ → Field n M) (b i j : I) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, a r i*qpLeg V r i b*qpLeg V (t-r) j i

theorem inner_leg_cont (V : VType) {a : ℝ → Field n M} (h : Continuous a) (b i j : I) :
    Continuous (innerLeg V a b i j) := by
  unfold innerLeg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  exact ((((continuous_apply i).comp h).comp continuous_snd).mul
    ((qp_continuous V i b).comp continuous_snd)).mul
      ((qp_continuous V j i).comp (continuous_fst.sub continuous_snd))

theorem second_expand (V : VType) {a : ℝ → Field n M} (h : Continuous a) (s : ℝ) (b d : I) :
    secondInsertion V a b s d=
      ∑ j, ∑ i, ∫ t in (0:ℝ)..s, a t j*innerLeg V a b i j t*ppLeg V (s-t) d j := by
  apply Finset.sum_congr rfl
  intro j _
  have e (i : I) : Continuous (fun t => a t j*innerLeg V a b i j t*ppLeg V (s-t) d j) :=
    (((continuous_apply j).comp h).mul (inner_leg_cont V h b i j)).mul
      ((pp_continuous V d j).comp (continuous_const.sub continuous_id))
  rw [←intervalIntegral.integral_finset_sum (fun i _ => (e i).intervalIntegrable 0 s)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [←Finset.sum_mul,←Finset.mul_sum]
  rfl

/-- The two negative force factors give the positive prefactor of Round 1 (6). -/
theorem ordered_insertion (V : VType) (ε : ℝ) (c : Field n M) {x : P → ℝ}
    (h : ∀ i, Continuous (fun r => x (r,i))) {s : ℝ} (hs : 0≤s) (b d : BathPort M) :
    secondInsertion V (fieldRate ε c x) (heatSite b) s (heatSite d)=
      (3*ε)^2*∑ i, ∑ j, ∫ r in insertionDomain s, chainSample V c x s i j b d r := by
  rw [second_expand V (rate_cont h ε c),Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [insertion_iterated (chain_sample_cont V c h s i j b d) hs,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [innerLeg]
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_mul_const,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [chainSample,orderedChain,fieldRate]
  ring


end
end SlabHeat3D
