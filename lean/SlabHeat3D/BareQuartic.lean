import SlabHeat3D.BareFlowLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

/-- Signed coefficient of the physical momentum derivative B. -/
def bareKick (ν : ℝ) (i : I) (x : Ph) : ℂ :=
  ((3*bareVariance ν i*x.1 i-x.1 i^3:ℝ):ℂ)

/-- D₄, including the constant Wick subtraction, and L₀D₄. -/
def bareQuartic (ν : ℝ) (x : Ph) : ℂ :=
  (1/4:ℂ)*∑ i : I,((x.1 i^4-6*bareVariance ν i*x.1 i^2+3*bareVariance ν i^2:ℝ):ℂ)

def bareScore (ν : ℝ) (x : Ph) : ℂ :=
  -(∑ i : I,(x.2 i:ℂ)*bareKick ν i x)

attribute [local fun_prop] phase_position_temperate phase_momentum_temperate

@[local fun_prop] theorem bare_complex_growth {f : Ph → ℝ} (h : TG f) :
    TG (fun x => (f x:ℂ)) := Complex.ofRealCLM.hasTemperateGrowth.comp h

theorem bare_kick_growth (ν : ℝ) (i : I) : TG (bareKick ν i) := by
  unfold bareKick
  fun_prop

theorem bare_quartic_growth (ν : ℝ) : TG (bareQuartic (n:=n) (M:=M) ν) := by
  unfold bareQuartic
  fun_prop

theorem bare_score_growth (ν : ℝ) : TG (bareScore (n:=n) (M:=M) ν) := by
  unfold bareScore bareKick
  fun_prop

theorem bare_kick_direction (ν : ℝ) (i : I) (x : Ph) :
    fderiv ℝ (bareKick ν i) x (momentumDirection i)=0 := by
  have d := ((bare_kick_growth ν i).1.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (momentumDirection i)
  have e : (fun t : ℝ => bareKick ν i (x+t • momentumDirection i))=fun _ => bareKick ν i x := by
    funext t
    simp [bareKick,momentumDirection]
  change HasDerivAt (fun t : ℝ => bareKick ν i (x+t • momentumDirection i)) _ 0 at d
  rw [e] at d
  exact d.unique (hasDerivAt_const _ _)

theorem bare_quartic_deriv (ν t : ℝ) (x : Ph) :
    HasDerivAt (fun s => bareQuartic ν (bareState ν s x)) (bareScore ν (bareState ν t x)) t := by
  have d (i : I) := bare_position_deriv ν t x i
  have b (i : I) := ((((d i).pow 4).sub (((d i).pow 2).const_mul
    (6*bareVariance ν i))).add_const (3*bareVariance ν i^2)).ofReal_comp
  apply ((HasDerivAt.fun_sum (u:=univ) (fun i _ => b i)).const_mul (1/4:ℂ)).congr_deriv
  rw [bareScore,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold bareKick
  push_cast
  ring

end
end SlabHeat3D
