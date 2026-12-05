import SlabHeat3D.ForceSourceRows
import SlabHeat3D.PairMatrixBounds
import SlabHeat3D.EnergyChartMatrix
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

theorem force_input_energy (t : ℝ) (j : I) (b : J) :
    S t (e b) (.inr j)=energyChart W (hartreeState W W⁻¹ t (0,Pi.single j 1)) b := by
  have h := coefficient_state_flow_duality W (e b) (prow j) t
  rw [dotProduct_single,single_dotProduct,mul_one,one_mul] at h
  have d : energyChart W (0,Pi.single j 1)=prow j := by
    rw [kick_chart]
    funext a
    cases a <;> simp [kickVector,Pi.single_apply]
  change _=energyChart W (D (oneStateFlow W t (energyChart W (0,Pi.single j 1)))) b
  rw [chart_decode_energy _ _ (physical_energy_root_inverse hν unitSpring he hs).2.1,d,h]

def forceColumnMass (U : Root) (t : ℝ) (j : I) :=
  (∑ i,qpLeg U t i j^2)+(∑ i,ppLeg U t i j^2)

theorem force_column_mass_sum (U : Root) (t : ℝ) :
    (∑ o : BathPort M,forceColumnMass U t (heatSite o))=forcePortMass U t := by
  simp only [forceColumnMass,forcePortMass,legMass,sum_add_distrib]
  exact congrArg₂ (·+·) sum_comm sum_comm

/-- Apply the entire input matrix to a physical face column before
summing the output momentum rows. This preserves the time weight. -/
theorem force_outgoing_mass {A : Quad} {K : ℝ} (hk : 0≤K) (ha : PairBound A K)
    (t : ℝ) (j : I) :
    (∑ i,‖forceOutgoing W A t i j‖^2)≤K^2*(forwardCost ν 1)^2*forceColumnMass W t j := by
  let x := hartreeState W W⁻¹ t (0,Pi.single j 1)
  let v := fun b => (energyChart W x b:ℂ)
  have a := pow_le_pow_left₀ (coeff_nonneg _)
    (matrix_pair_action (A:=Matrix.of A) hk ha v) 2
  rw [mul_pow,c_length_sq,c_length_sq] at a
  have b : cMass v≤(forwardCost ν 1)^2*forceColumnMass W t j := by
    have p := forward_root_bound hν unitSpring he hs x.1
    have q := one_le_pow₀ (forward_cost_one (ν:=ν) unitSpring) (n:=2)
    unfold cMass v
    simp only [Fintype.sum_sum_type,Complex.norm_real,Real.norm_eq_abs,sq_abs,energyChart,
      Sum.elim_inl,Sum.elim_inr]
    rw [forceColumnMass,mul_add]
    exact add_le_add p (le_mul_of_one_le_left (by positivity) q)
  rw [mul_assoc]
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _)))
  rw [cMass,Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  simp_rw [forceOutgoing,force_input_energy hν he hs]
  exact le_rfl

end
end SlabHeat3D
