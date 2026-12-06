import SlabHeat3D.ForceOutgoingMass
import SlabHeat3D.ForceResidualBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- Dependence on the two still visible sizes, the diagonal bound d
and the energy covariance defect R. -/
def forceReadCost (ν K d R : ℝ) :=
  (d+K*(R*(1/ν))+R*(1/ν)*(1/ν))*(1+K^2*(forwardCost ν 1)^2)

theorem force_leg_product {a b d x y : ℂ} {D₀ X Y : ℝ}
    (hd : ‖d‖≤D₀) (hx : ‖x‖≤X) (hy : ‖y‖≤Y) :
    ‖a^2*(d+x)+a*b*y‖≤(D₀+X+Y)*(‖a‖^2+‖b‖^2) := by
  have p := (norm_nonneg d).trans hd
  have q := (norm_nonneg x).trans hx
  have r := (norm_nonneg y).trans hy
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,norm_mul,norm_mul,add_mul (D₀+X)]
  refine add_le_add ?_ ?_
  · rw [mul_comm (D₀+X)]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) ((norm_add_le d x).trans
      (add_le_add hd hx)) (norm_nonneg _) (by positivity)
  · rw [mul_comm Y]
    exact mul_le_mul (by nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖])
      hy (norm_nonneg _) (by positivity)

theorem force_site_cost {A : Quad} {K d R : ℝ} (hk : 0≤K) (ha : PairBound A K)
    (hr : 0≤R) (gap : ForceGapBound W ν ε R) (hd : 0≤d)
    (diag : ∀ i,‖forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i‖≤d)
    {t : ℝ} (ht : 0≤t) (j : I) :
    ‖∑ i : I,
      let a := (qpLeg W t i j:ℂ)
      let p := S t (qrow i)
      a^2*(forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i+forceMixedGap W ν ε A t i)+
        a*forceOutgoing W A t i j*(forceGap W ν ε p p:ℂ)‖≤
      forceReadCost ν K d R*forceColumnMass W t j := by
  let L := d+K*(R*(1/ν))+R*(1/ν)*(1/ν)
  have p : 0≤L := by unfold L; positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun i => L*
    (‖(qpLeg W t i j:ℂ)‖^2+‖forceOutgoing W A t i j‖^2)) ?_).trans ?_)
  · intro i _
    obtain ⟨a,b⟩ := force_residual_bounds hν he hs hk ha hr gap ht i
    exact force_leg_product (diag i) a b
  · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum,sum_add_distrib]
    rw [forceReadCost,mul_assoc,add_mul (1:ℝ),one_mul]
    apply mul_le_mul_of_nonneg_left _ p
    exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (force_outgoing_mass hν he hs hk ha t j)

end
end SlabHeat3D
