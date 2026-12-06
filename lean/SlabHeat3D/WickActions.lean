import SlabHeat3D.WickSumBounds
import SlabHeat3D.BareGaussianLaw
import SlabHeat3D.HarmonicDirections
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "TG" => Function.HasTemperateGrowth

def wickD (d : Ph) (f : Ph → ℂ) (x : Ph) := fderiv ℝ f x d

def wickA (W : Root) (i : S) (f : Ph → ℂ) (x : Ph) :=
  (x.1 i:ℂ)*f x-wickD (harmonicVector W (siteLeg i)) f x

variable {f : Phase n M → ℂ} (d : Phase n M) (W : Matrix (Site n M) (Site n M) ℝ) (i : Site n M)

theorem wickD_growth (h : TG f) : TG (wickD d f) := bare_direction_growth h d

theorem wickA_growth (h : TG f) : TG (wickA W i f) := by
  have t := Complex.ofRealCLM.hasTemperateGrowth.comp (siteLeg i).hasTemperateGrowth
  change TG (fun x => (siteLeg i x:ℂ)) at t
  simp_rw [site_leg_apply] at t
  exact (t.mul h).sub (wickD_growth _ h)

theorem wickD_sum {ι : Type*} [Fintype ι] (p : ι → Ph → ℂ) (h : ∀ j,TG (p j)) :
    wickD d (fun x => ∑ j,p j x)=fun x => ∑ j,wickD d (p j) x := by
  funext x
  unfold wickD
  rw [fderiv_fun_sum (fun j _ => ((h j).1.differentiable (by simp)) x),
    ContinuousLinearMap.sum_apply]

theorem wickA_sum {ι : Type*} [Fintype ι] (p : ι → Ph → ℂ) (h : ∀ j,TG (p j)) :
    wickA W i (fun x => ∑ j,p j x)=fun x => ∑ j,wickA W i (p j) x := by
  funext x
  simp only [wickA,wickD_sum _ p h,mul_sum,sum_sub_distrib]

theorem wickD_term {a : Ph → ℝ} (ha : TG a) (z : ℂ) (x : Ph) :
    wickD d (fun y => (a y:ℂ)*z) x=(fderiv ℝ a x d:ℂ)*z := by
  have e := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((ha.1.differentiable (by simp)) x).hasFDerivAt).mul_const z
  unfold wickD
  rw [show fderiv ℝ (fun y => (a y:ℂ)*z) x=_ from e.fderiv,mul_comm]
  rfl

theorem wickD_commute (h : TG f) (x : Ph) :
    let v := harmonicVector W (siteLeg i)
    wickD v (wickA W i f) x=wickA W i (wickD v f) x+(siteLeg i v:ℂ)*f x := by
  intro v
  have a := Complex.ofRealCLM.hasFDerivAt.comp x (siteLeg i).hasFDerivAt
  have b := ((h.1.differentiable (by simp)) x).hasFDerivAt
  have c := (((wickD_growth v h).1.differentiable (by simp)) x).hasFDerivAt
  have e := ((a.mul b).sub c).fderiv
  have u := DFunLike.congr_fun e v
  change fderiv ℝ (fun y => (siteLeg i y:ℂ)*f y-wickD v f y) x v=
    (siteLeg i x:ℂ)*wickD v f x+f x*(siteLeg i v:ℂ)-wickD v (wickD v f) x at u
  simp_rw [site_leg_apply i] at u ⊢
  unfold wickA wickD
  exact u.trans (by unfold wickD; ring)

end
end SlabHeat3D.EulerSum
