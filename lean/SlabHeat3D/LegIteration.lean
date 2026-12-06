import SlabHeat3D.OrderedPair
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
local notation "Track" => ℝ → ι → ℝ
local notation "Leg" => ℝ → ι → ι → ℝ

def legStep (L : Leg) (a Y : Track) (t : ℝ) (d : ι) :=
  ∑ j, ∫ r in (0:ℝ)..t, a r j*Y r j*L (t-r) d j

variable {L : ℝ → ι → ι → ℝ} {a X Y : ℝ → ι → ℝ}

omit [Fintype ι] in
theorem leg_integrand (h : ∀ i j, Continuous (fun t => L t i j))
    (c : Continuous a) (e : Continuous Y) (t : ℝ) (d j : ι) :
    Continuous (fun r => a r j*Y r j*L (t-r) d j) :=
  (((continuous_apply j).comp c).mul ((continuous_apply j).comp e)).mul
    ((h d j).comp (continuous_const.sub continuous_id))

theorem leg_step_cont (h : ∀ i j, Continuous (fun t => L t i j))
    (c : Continuous a) (e : Continuous Y) : Continuous (legStep L a Y) := by
  apply continuous_pi
  intro d
  unfold legStep
  apply continuous_finset_sum
  intro j _
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  exact ((((continuous_apply j).comp c).comp continuous_snd).mul
    (((continuous_apply j).comp e).comp continuous_snd)).mul
      ((h d j).comp (continuous_fst.sub continuous_snd))

theorem leg_step_sum (h : ∀ i j, Continuous (fun t => L t i j))
    (c : Continuous a) (e : Continuous Y) (t : ℝ) (d : ι) :
    (∫ r in (0:ℝ)..t, ∑ j, a r j*Y r j*L (t-r) d j)=legStep L a Y t d :=
  intervalIntegral.integral_finset_sum (fun j _ => (leg_integrand h c e t d j).intervalIntegrable ..)

theorem leg_step_add (h : ∀ i j, Continuous (fun t => L t i j))
    (c : Continuous a) (e : Continuous X) (f : Continuous Y) :
    legStep L a (X+Y)=legStep L a X+legStep L a Y := by
  funext t d
  simp only [legStep,Pi.add_apply,mul_add,add_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_add
    ((leg_integrand h c e t d j).intervalIntegrable ..)
    ((leg_integrand h c f t d j).intervalIntegrable ..)

theorem leg_step_congr {T : ℝ} (k : EqOn X Y (Icc 0 T)) :
    EqOn (legStep L a X) (legStep L a Y) (Icc 0 T) := by
  intro t ht
  funext d
  apply Finset.sum_congr rfl
  intro j _
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only
  rw [k (show r∈Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)]

theorem iterate_tangent {Q : ℝ → ι → ι → ℝ}
    (p : ∀ i j, Continuous (fun t => L t i j)) (q : ∀ i j, Continuous (fun t => Q t i j))
    (c : Continuous a) (f : Continuous X) (y : Continuous Y) {T : ℝ}
    (k : EqOn Y (X+legStep Q a Y) (Icc 0 T)) :
    EqOn (legStep L a Y)
      (legStep L a X+legStep L a (legStep Q a X)+legStep L a (legStep Q a (legStep Q a Y))) (Icc 0 T) := by
  have d := leg_step_cont q c y
  have b : EqOn (legStep Q a Y) (legStep Q a X+legStep Q a (legStep Q a Y)) (Icc 0 T) := by
    rw [←leg_step_add q c f d]
    exact leg_step_congr k
  have g := leg_step_congr (L:=L) (a:=a) k
  rw [leg_step_add p c f d] at g
  have r := leg_step_congr (L:=L) (a:=a) b
  rw [leg_step_add p c (leg_step_cont q c f) (leg_step_cont q c d)] at r
  rw [add_assoc]
  exact fun t ht => (g ht).trans (congrArg (legStep L a X t+·) (r ht))


end
end SlabHeat3D
