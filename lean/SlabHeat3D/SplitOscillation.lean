import SlabHeat3D.RectangleBound
import SlabHeat3D.GraphOscillation
import SlabHeat3D.NormalOscillation
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem quadratic_primitive {a b t κ : ℝ} (ht : 0<t) (hk : 1≤|2*κ|) :
    PrimitiveBound a b t (oscRate 2 1 t) (fun y => κ*y^2) := by
  have eq : deriv (fun y : ℝ => κ*y^2)=fun y => 2*κ*y := by
    funext y
    have k := (((hasDerivAt_id' y).pow 2).const_mul κ).deriv
    simpa only [Nat.reduceSub,pow_one,mul_one,mul_assoc,mul_left_comm] using k
  apply scaled_primitive le_rfl (by norm_num) ht
  · intro x _
    fun_prop
  intro x _
  change 1≤1*|deriv (deriv (fun y : ℝ => κ*y^2)) x|
  rw [eq,((hasDerivAt_id' x).const_mul (2*κ)).deriv,mul_one,one_mul]
  exact hk

def splitCost (s : ℝ) :=
  12*(28*(16*s)^((1:ℝ)/3)+60*(512*s)^((1:ℝ)/4))

theorem split_rate {s t : ℝ} (hs : 0<s) (ht : 1≤t) (j : Bool) :
    oscRate (graphOrder j) (graphMass j s) t*oscRate 2 1 t≤
      splitCost s*t^(-((3:ℝ)/4)) := by
  have pt : 0<t := by linarith
  have k : t^(-((1:ℝ)/3))*t^(-((1:ℝ)/2))≤t^(-((3:ℝ)/4)) := by
    rw [←Real.rpow_add pt]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have l : t^(-((1:ℝ)/4))*t^(-((1:ℝ)/2))=t^(-((3:ℝ)/4)) := by
    rw [←Real.rpow_add pt]
    norm_num
  let A := 28*(16*s)^((1:ℝ)/3)
  let B := 60*(512*s)^((1:ℝ)/4)
  have a : 0≤A := by unfold A; positivity
  have b : 0≤B := by unfold B; positivity
  have m : 0≤t^(-((3:ℝ)/4)) := by positivity
  have r₂ : oscRate 2 1 t=12*t^(-((1:ℝ)/2)) := by norm_num [oscRate,oscCost]
  rw [r₂]
  cases j
  · have r : oscRate (graphOrder false) (graphMass false s) t=B*t^(-((1:ℝ)/4)) := by
      norm_num [graphOrder,graphMass,oscRate,oscCost,B]
    rw [r]
    change _≤12*(A+B)*_
    linarith only [congrArg (B*·) l,mul_nonneg a m]
  · have r : oscRate (graphOrder true) (graphMass true s) t=A*t^(-((1:ℝ)/3)) := by
      norm_num [graphOrder,graphMass,oscRate,oscCost,A]
    rw [r]
    change _≤12*(A+B)*_
    linarith only [mul_le_mul_of_nonneg_left k a,mul_nonneg b m]

/-- Integral after splitting off one pure square. The transformed amplitude
may couple the two coordinates. -/
theorem split_oscillation {F : Direction → ℝ} {V : Set Direction} {s t a b c d κ A B L : ℝ}
    {o e n : Direction} {g : ℝ → ℝ} {j : Bool} {w W : ℝ → ℝ → ℂ}
    (hab : a≤b) (hcd : c≤d) (hs : 0<s) (ht : 1≤t) (hk : 1≤|2*κ|)
    (h : PatchType F s V e n j) (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z)
    (seg : LevelSegment F V o e n g L a b) (amp : RectangleAmplitude a b c d A B w W) :
    ‖rectangleOsc a b c d t (graphPhase F o e n g L) (fun y => κ*y^2) w‖≤
      splitCost s*t^(-((3:ℝ)/4))*(A+(d-c)*B) := by
  have pt : 0<t := by linarith
  have ha := (line_budget_nonneg hab _).trans amp.top_cost
  have hb := (line_budget_nonneg hab _).trans (amp.mixed_cost c (left_mem_Icc.mpr hcd))
  exact (rectangle_bound hab hcd (osc_rate_nonneg (graph_mass_pos hs j) pt _)
    (osc_rate_nonneg (by norm_num) pt _) (graph_primitive hs pt h sm seg)
    (quadratic_primitive pt hk) amp).trans
      (mul_le_mul_of_nonneg_right (split_rate hs ht j)
        (add_nonneg ha (mul_nonneg (sub_nonneg.mpr hcd) hb)))

end Dispersion

end
end SlabHeat3D
