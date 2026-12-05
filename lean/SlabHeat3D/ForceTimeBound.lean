import SlabHeat3D.ForceSiteCost
import SlabHeat3D.SourceFrequencyBrackets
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

/-- The pointwise estimate in the proof of (114), with the full
squared incoming matrix still inside the time integral. -/
theorem force_time_bound {A : Quad} (sym : ∀ a b,A a b=A b a)
    {K d R : ℝ} (hk : 0≤K) (ha : PairBound A K)
    (hr : 0≤R) (gap : ForceGapBound W ν ε R) (hd : 0≤d)
    (diag : ∀ i,‖forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i‖≤d)
    {t : ℝ} (ht : 0≤t) :
    ‖harmonicSourcePair ν ε W (hartreePerturbation C
      (energyAppellTensor W ρ (halfSlots A))) t‖≤
      3*forceReadCost ν K d R*(forcePortMass W t/V) := by
  have p : 0<V := slab_volume_pos
  rw [force_source_rows hν he hs sym ht,norm_mul,norm_div,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum (g:=fun o => forceReadCost ν K d R*forceColumnMass W t (heatSite o)) ?_))
    (by positivity : 0≤3/V)).trans_eq ?_
  · intro o _
    have e' : ‖faceSign o‖=1 := by unfold faceSign; split <;> simp
    rw [norm_mul,e',one_mul]
    exact force_site_cost hν he hs hk ha hr gap hd diag ht _
  · rw [←mul_sum,force_column_mass_sum]
    ring

include hn in
theorem force_time_integrable (A : Quad) (T : ℝ) :
    IntegrableOn (fun t => harmonicSourcePair ν ε W
      (hartreePerturbation C (energyAppellTensor W ρ (halfSlots A))) t) (Ioc 0 T) := by
  have c := (first_clock_cont hν he hs hn (wick_tensor_mem W ρ (halfSlots A))).div_const (V:ℂ)
  apply c.integrableOn_Ioc.congr_fun _ measurableSet_Ioc
  intro t h
  simp only [firstSourceClock,max_eq_left h.1.le,harmonic_source_zero_time hν he hs]

include hn in
theorem force_time_integral {A : Quad} (sym : ∀ a b,A a b=A b a)
    {K d R : ℝ} (hk : 0≤K) (ha : PairBound A K)
    (hr : 0≤R) (gap : ForceGapBound W ν ε R) (hd : 0≤d)
    (diag : ∀ i,‖forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i‖≤d)
    (T : ℝ) :
    (∫ t in Ioc 0 T,‖harmonicSourcePair ν ε W (hartreePerturbation C
      (energyAppellTensor W ρ (halfSlots A))) t‖)≤
      3*forceReadCost ν K d R*((1/ν^2+1)/2) := by
  obtain ⟨i,h⟩ := force_port_normalized (n:=n) (M:=M) hν he hs T
  have l := (force_time_integrable hν he hs hn A T).norm
  refine (integral_mono_ae l (i.const_mul (3*forceReadCost ν K d R)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact force_time_bound hν he hs sym hk ha hr gap hd diag ht.1.le
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by unfold forceReadCost; positivity)

end
end SlabHeat3D
