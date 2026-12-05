import SlabHeat3D.RecordSiteRows
import SlabHeat3D.RecordWickMean
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

def siteWick (W : Root) (i : I) (v : J → ℝ) :=
  recordWick W (energyTestRow W (siteTestRow i)) (energyTestRow W v)

theorem site_wick_value (i : I) (v : J → ℝ) (x : Ph) :
    siteWick U i v x=(x.1 i^3-3*vH i*x.1 i)*(v ⬝ᵥ energyChart 1 x) := by
  rw [siteWick,recordWick,wickLeft,site_record_variance hν he hs,site_read hν he hs,
    chart_read_value,energy_test_value hν he hs]

theorem site_wick_reverse (i : I) (v : J → ℝ) (x : Ph) :
    siteWick U i v (momentumReverse x)=siteWick U i (reflectedRow v) x := by
  rw [site_wick_value hν he hs,site_wick_value hν he hs,reflected_row_value]
  rfl

theorem record_force_sum {a : ℝ} (ha : 0≤a) (x : Ph) :
    hartreePerturbation vH (recordSource U a) x=
      -∑ i,(siteWick U i (recordRow U a i) x:ℂ) := by
  rw [hartreePerturbation,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [record_momentum_native hν he hs ha,site_wick_value hν he hs]
  push_cast
  ring

/-- The internal contraction d_ai in R1 (4), before the integration
by parts of R5 (37). -/
def recordD (W : Root) (a : ℝ) (i : I) :=
  ∫ x : Ph,(x.1 i:ℂ)*fderiv ℝ (recordSource W a) x (momentumDirection i) ∂referenceGibbs W

theorem record_d_pair {a : ℝ} (ha : 0≤a) (i : I) :
    recordD U a i=
      ((energyTestRow U (siteTestRow i) ⬝ᵥ energyTestRow U (recordRow U a i):ℝ):ℂ) := by
  rw [recordD,←chart_read_pair hν he hs,←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [site_read hν he hs,chart_read_value,energy_test_value hν he hs,
      record_momentum_native hν he hs ha,Complex.ofReal_mul]

theorem record_d_reflected {a : ℝ} (ha : 0≤a) (i : I) :
    ((energyTestRow U (siteTestRow i) ⬝ᵥ
      energyTestRow U (reflectedRow (recordRow U a i)):ℝ):ℂ)=recordD U a i := by
  rw [record_d_pair hν he hs ha,site_record_initial hν he hs,site_record_initial hν he hs]
  simp [reflectedRow,momentumSign]

end
end SlabHeat3D
