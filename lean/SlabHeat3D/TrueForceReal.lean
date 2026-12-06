import SlabHeat3D.TrueForceMoment
import SlabHeat3D.TrueForceAxisSum
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e
local notation "cH" => hartreeProfile n M p zero_le_one he s
local notation "C₀" => forceVarianceCost ν
local notation "Y₀" => (I → (Ph →L[ℝ] ℝ))

def forceRealCost (ν K : ℝ) := forceVarianceCost ν^2*(3*forceSiteCost ν K)

private theorem force_derivative_odd (c : Field n M) (Y : Y₀) (v x : Ph) :
    fderiv ℝ (trueForceForm c Y) (-x) v= -fderiv ℝ (trueForceForm c Y) x v := by
  rw [true_force_first,true_force_first,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [centeredCubic,forceSlope,Prod.fst_neg,Pi.neg_apply,map_neg]
  ring

include p he s
private theorem hessian_integral (Y : Y₀) {K : ℝ}
    (k : ∀ i, (∑ j : J,Y i (forceAxis j)^2)≤K) :
    (∑ j : J,∑ l : J,∫ x,(fderiv ℝ
      (fun t => fderiv ℝ (trueForceForm cH Y) t (forceAxis j)) x (forceAxis l))^2 ∂G)≤
      3*(V*forceSiteCost ν K) := by
  let H := fun (j l : J) (x : Ph) => (fderiv ℝ
    (fun t => fderiv ℝ (trueForceForm cH Y) t (forceAxis j)) x (forceAxis l))^2
  let D := fun i => forceSiteTerm cH i (Y i)
  have a (j l) : Integrable (H j l) G :=
    (physical_temperate_integrable p zero_le_one he
      ((phase_direction_temperate (phase_direction_temperate (true_force_growth cH Y)
        (forceAxis j)) (forceAxis l)).pow 2)).1
  have b (i) : Integrable (D i) G :=
    (physical_temperate_integrable p zero_le_one he (force_site_term_growth cH i (Y i))).1
  have q (x) : (∑ j,∑ l,H j l x)≤3*∑ i,D i x := by
    simp only [H,true_force_second]
    exact force_axis_sum (fun i => 6*x.1 i*Y i x) (fun i => forceSlope cH i x)
      (fun i j => Y i (forceAxis j))
  have r := integral_mono
    (integrable_finset_sum univ (fun j _ => integrable_finset_sum univ (fun l _ => a j l)))
    ((integrable_finset_sum univ (fun i _ => b i)).const_mul (3:ℝ)) q
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => b i),
    integral_finset_sum _ (fun j _ => integrable_finset_sum univ (fun l _ => a j l))] at r
  have t (j) := integral_finset_sum univ (fun l _ => a j l)
  simp_rw [t] at r
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum (fun i _ => true_force_site p he s i (Y i) (k i))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
  push_cast
  ring

/-- R8 (65), first estimate on the real part or imaginary part.
Use global sign for each derivative. The force itself needs its own centering. -/
theorem true_force_real (Y : Y₀) {K : ℝ}
    (k : ∀ i, (∑ j : J,Y i (forceAxis j)^2)≤K)
    (zero : (∫ x,trueForceForm cH Y x ∂G)=0) :
    (∫ x,trueForceForm cH Y x^2 ∂G)≤V*forceRealCost ν K := by
  have a := true_force_variance p he s (true_force_growth cH Y)
  rw [zero,zero_pow (by decide : 2≠0),sub_zero] at a
  have b (j : J) := true_force_variance p he s
    (phase_direction_temperate (true_force_growth cH Y) (forceAxis j))
  have d (j : J) := force_odd_zero
    (phase_direction_temperate (true_force_growth cH Y) (forceAxis j))
    (force_derivative_odd cH Y (forceAxis j)) ν e
  have c : 0≤C₀ := by unfold forceVarianceCost; positivity
  have w := sum_le_sum (s:=univ) (fun j _ => b j)
  simp_rw [d,zero_pow (by decide : 2≠0),sub_zero] at w
  rw [←mul_sum] at w
  refine (a.trans (mul_le_mul_of_nonneg_left w c)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hessian_integral p he s Y k) c)
      c).trans_eq (by unfold forceRealCost; ring)

end
end SlabHeat3D
