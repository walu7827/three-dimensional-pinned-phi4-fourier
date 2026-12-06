import SlabHeat3D.Return42Graph
import SlabHeat3D.MirrorReturn
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "q" => fun (W : Root) (i : S) => energyTestRow W (siteTestRow i)
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs
local notation "Pert" => hartreePerturbation C₀

/-- The Hessian of the propagated quadratic input from the first
force. Its negative momentum row is the coefficient of D₄₂. -/
def hessian42 (W : Root) (d : S → ℂ) (t : ℝ) :=
  transportedHessian W (returnInputMatrix W d) t

def output42 (W : Root) (d : S → ℂ) (t : ℝ) :=
  fourthInput W (hessian42 W d t)

theorem hessian42_sym (W : Root) (d : S → ℂ) (t : ℝ) (a b : J) :
    hessian42 W d t a b=hessian42 W d t b a :=
  transport_symmetric (return_site_sym W _) W t a b

/-- Both signs and the two choices of differentiated label are
retained. This is the coefficient including the outer minus sign. -/
theorem hessian42_entry (W : Root) (d : S → ℂ) (t : ℝ) (a b : J) :
    -hessian42 W d t a b=∑ i,6*d i*(oneCoefficientFlow W t (q W i) a:ℂ)*
      (oneCoefficientFlow W t (q W i) b:ℂ) := by
  unfold hessian42 transportedHessian cPair returnInputMatrix returnSiteMatrix
  simp only [energyColumn,←coefficient_entry_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_sum,sum_mul,←sum_neg_distrib]
  conv_lhs => enter [2,j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem position_chart_row (W : Root) (l : S) (j : J) :
    complexChart W⁻¹ (.inl l) j=(q W l j:ℂ) := by
  simp only [return_site_row]
  cases j <;> rfl

theorem position_evolution_row (t : ℝ) (i : S) (b : J) :
    (physicalEvolution U t*complexChart U⁻¹) (.inl i) b=
      (oneCoefficientFlow U t (q U i) b:ℂ) := by
  rw [physical_evolution_chart,Matrix.mul_assoc,Matrix.mul_assoc,
    short_chart_cancel _ _ (physical_energy_root_inverse hν zero_le_one he hs).2.1,mul_one,
    Matrix.mul_apply,←coefficient_entry_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => by
    rw [position_chart_row,Complex.ofReal_mul,mul_comm]
    rfl

theorem position_momentum_column (t : ℝ) (i l : S) :
    physicalEvolution U t (.inl i) (.inr l)=
      (oneCoefficientFlow U t (q U i) (.inr l):ℂ) := by
  rw [←position_evolution_row,Matrix.mul_apply,Fintype.sum_sum_type]
  simp [complexChart,chartEntry,apply_ite]

/-- The complete outer force on the propagated quadratic is the
sum of this fourth Wick output and its exact second projection. -/
theorem output42_split (d : S → ℂ) {t : ℝ} (ht : 0≤t) :
    let Y := harmonicTransition U t (fourthWick U (returnInputMatrix U d))
    let Q := fourthWick U (returnInputMatrix U (forceDiagonal U Y))
    IsHarmonicTwo U (Pert Y) Q ∧ Pert Y=output42 U d t+Q := by
  dsimp only
  unfold fourthWick
  rw [harmonic_wick_transition hν zero_le_one he hs ht,transport_half_slots]
  exact ⟨return_force_projection hν he hs (hessian42_sym U d t),
    sub_eq_iff_eq_add.mp (return_force_split hν he hs (hessian42_sym U d t))⟩

end
end SlabHeat3D.EulerSum
