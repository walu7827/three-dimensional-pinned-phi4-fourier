import SlabHeat3D.NativeRecordRow
import SlabHeat3D.RecordAffine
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

def siteTestRow (i : I) : J → ℝ := Pi.single (.inl i) 1

def reflectedRow (v : J → ℝ) : J → ℝ := fun j => v j*momentumSign j

theorem reflected_row_value (v : J → ℝ) (x : Ph) :
    reflectedRow v ⬝ᵥ energyChart 1 x=v ⬝ᵥ energyChart 1 (momentumReverse x) := by
  simp [reflectedRow,dotProduct,Fintype.sum_sum_type,energyChart,momentumReverse,momentumSign]

theorem site_read (i : I) (x : Ph) :
    chartRead U (energyTestRow U (siteTestRow i)) x=x.1 i := by
  rw [chart_read_value,energy_test_value hν he hs]
  simp [siteTestRow,energyChart]

theorem site_record_cov (i : I) (v : J → ℝ) (t : ℝ) :
    (recordCov U t (siteTestRow i) v:ℂ)=
      ∑ b,nativeTwoTime U K⁻¹ t (.inl i) b*(v b:ℂ) := by
  rw [record_cov_native hν he hs,sum_comm]
  simp [siteTestRow,Pi.single_apply,apply_ite,ite_mul]

theorem site_site_cov (i j : I) (t : ℝ) :
    (recordCov U t (siteTestRow i) (siteTestRow j):ℂ)=
      nativeTwoTime U K⁻¹ t (.inl i) (.inl j) := by
  rw [site_record_cov hν he hs]
  simp [siteTestRow,Pi.single_apply,apply_ite]

theorem record_cov_initial (v w : J → ℝ) (W : Root) :
    recordCov W 0 v w=energyTestRow W v ⬝ᵥ energyTestRow W w := by
  simp [recordCov,oneCoefficientFlow]

theorem site_record_initial (i : I) (v : J → ℝ) :
    energyTestRow U (siteTestRow i) ⬝ᵥ energyTestRow U v=
      ∑ j,K⁻¹ i j*v (.inl j) := by
  apply Complex.ofReal_injective
  rw [←record_cov_initial,site_record_cov hν he hs]
  simp [nativeTwoTime,physical_hartree_state_initial hν oneSpring he hs,
    Fintype.sum_sum_type,nativeColumn,energyChart,Pi.single_apply,mulVec,dotProduct,eq_comm,apply_ite]

theorem site_record_variance (i : I) :
    energyTestRow U (siteTestRow i) ⬝ᵥ energyTestRow U (siteTestRow i)=vH i := by
  rw [site_record_initial hν he hs]
  simp [siteTestRow,Pi.single_apply,mul_ite]
  exact ((physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).2.1 i).symm

end
end SlabHeat3D
