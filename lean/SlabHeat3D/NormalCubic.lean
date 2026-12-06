import SlabHeat3D.WickActions
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

variable (i : Site n M) (W : Matrix (Site n M) (Site n M) ℝ)
local notation "A" => wickA W i
local notation "v" => harmonicVector W (siteLeg i)
local notation "D" => wickD v
local notation "c" => (siteLeg i v:ℂ)
variable {f g : Phase n M → ℂ}

theorem wickA_add_mul (hf : TG f) (hg : TG g) (z : ℂ) (x : Ph) :
    A (fun y => f y+z*g y) x=A f x+z*A g x := by
  have e := (((hf.1.differentiable (by simp)) x).hasFDerivAt.add
    (((hg.1.differentiable (by simp)) x).hasFDerivAt.const_mul z)).fderiv
  have t := DFunLike.congr_fun e v
  change wickD v (fun y => f y+z*g y) x=wickD v f x+z*wickD v g x at t
  simp only [wickA,t]
  ring

/-- The internal pairings of the three new positions contribute
exactly 3 c q. The surviving derivatives hit only old labels. -/
theorem normal_cubic (h : TG f) (x : Ph) :
    ((x.1 i:ℂ)^3-3*c*(x.1 i:ℂ))*f x=
      A (A (A f)) x+3*A (A (D f)) x+3*A (D (D f)) x+D (D (D f)) x := by
  have a := wickA_growth W i h
  have d := wickD_growth v h
  have e : D (A f)=fun y => A (D f) y+c*f y := funext (wickD_commute W i h)
  have t : D (A (A f)) x=A (A (D f)) x+2*c*A f x := by
    rw [wickD_commute W i a,e,wickA_add_mul i W (wickA_growth W i d) h]
    ring
  have b : D (A (D f)) x=A (D (D f)) x+c*D f x := wickD_commute W i d x
  have m (p : Ph → ℂ) : (x.1 i:ℂ)*p x=A p x+D p x := by simp [wickA]
  let q : ℂ := x.1 i
  have s : q^2*f x=A (A f) x+2*A (D f) x+D (D f) x+c*f x := by
    linear_combination q*m f + m (A f) + m (D f) + congrFun e x
  linear_combination q*s + m (A (A f)) + 2*m (A (D f)) + m (D (D f)) + t + 2*b - 2*c*m f

end
end SlabHeat3D.EulerSum
