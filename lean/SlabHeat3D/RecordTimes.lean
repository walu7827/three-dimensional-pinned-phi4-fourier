import SlabHeat3D.SlabCross
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I


def spanTime (x y d : ℝ) := max (max d 0 + (y-d)) (max (-d) 0 + (d-x))

def recordTent (T u : ℝ) := max 0 (1-|u|/T)

theorem tent_range {T : ℝ} (ht : 0<T) (u : ℝ) :
    0≤recordTent T u ∧ recordTent T u≤1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem span_covers {x y d : ℝ} (hx : x≤d) (hy : d≤y) :
    max |x| |y| ≤ spanTime x y d := by
  have a : max d 0 + (y-d) ≤ spanTime x y d := le_max_left _ _
  have b : max (-d) 0 + (d-x) ≤ spanTime x y d := le_max_right _ _
  have i := le_max_left d (0:ℝ)
  have j := le_max_left (-d) (0:ℝ)
  have k := le_max_right d (0:ℝ)
  have l := le_max_right (-d) (0:ℝ)
  apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith

theorem record_weight {x y d e h T : ℝ} (hx : x≤d) (hy : d≤y)
    (he : 0≤e) (hh : 0≤h) (ht : 0<T) :
    recordTent T (e+spanTime x y d+h) =
      if spanTime x y d≤T then max 0 (1-(e+spanTime x y d+h)/T) else 0 := by
  have p := (abs_nonneg x).trans ((le_max_left _ _).trans (span_covers hx hy))
  rw [recordTent,abs_of_nonneg (by linarith)]
  split
  · rfl
  · exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by linarith)))

def windowDensity (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (T x y d : ℝ) (z : ℝ × ℝ) : ℂ :=
  let c := spanTime x y d
  (recordTent T (z.1+c+z.2):ℂ) *
    crossDensity V W (y-d) (d-x) x y (max d 0) (max (-d) 0)
      (c-max d 0-(y-d)) (c-max (-d) 0-(d-x)) 0 z

def windowBlock (V : Matrix I I ℝ) (W : BathPort M → BathPort M → ℂ) (T x y d : ℝ) := ∫ z, windowDensity V W T x y d z ∂outerTimes

theorem lag_measurable (V : Matrix I I ℝ) (i j : I) : Measurable (fun x => lagCov V x i j) := by
  have h (k l : I) : Continuous (fun t => positionReading V V⁻¹ t k l) := by
    have c : Continuous (fun t => oneCoefficientFlow V t (energyPositionRow V⁻¹ l)) :=
      continuous_iff_continuousAt.mpr (fun t => (one_coefficient_flow_derivative V _ t).continuousAt)
    unfold positionReading dotProduct
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((h i j).measurable.comp measurable_id.neg) (h j i).measurable


end
end SlabHeat3D
