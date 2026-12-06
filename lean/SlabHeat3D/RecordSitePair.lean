import SlabHeat3D.StationaryWickPair
import SlabHeat3D.RecordSiteSource
import SlabHeat3D.RecordBrackets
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

def recordSiteProduct (W : Root) (a b t : ℝ) (ij : I × I) (z : Ω) : ℂ :=
  (siteWick W ij.1 (recordRow W a ij.1) (referencePath W z t)*
    siteWick W ij.2 (reflectedRow (recordRow W b ij.2)) z.1:ℝ)

theorem record_site_integrable (a b : ℝ) {t : ℝ} (ht : 0≤t) (ij : I × I) :
    Integrable (recordSiteProduct U a b t ij) μ := by
  unfold recordSiteProduct siteWick
  refine (record_two_integrable hν he hs ht (record_wick_growth U
    (energyTestRow U (siteTestRow ij.1)) (energyTestRow U (recordRow U a ij.1)))
    (record_wick_growth U (energyTestRow U (siteTestRow ij.2))
      (energyTestRow U (reflectedRow (recordRow U b ij.2))))).ofReal.congr ?_
  filter_upwards [record_path_ae (n:=n) (M:=M) hν he hs t] with z hz
  rw [hz]
  rfl

theorem record_site_pair {a b t : ℝ} (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) (i j : I) :
    let C := nativeTwoTime U K⁻¹ t
    let P := instantRecord U a
    let R := (reverseColumns (instantRecord U b))ᵀ
    let Q := C (.inl i) (.inl j)
    (∫ z,recordSiteProduct U a b t (i,j) z ∂μ)=
      6*Q^3*(P*C*R) (.inr i) (.inr j)+
      18*Q^2*(C*R) (.inl i) (.inr j)*(P*C) (.inr i) (.inl j)+
      18*recordD U a i*recordD U b j*Q^2 := by
  intro C P R Q
  obtain ⟨l,m,o⟩ := record_cross_brackets hν he hs a b t i j
  simp only [recordSiteProduct,siteWick,integral_complex_ofReal,stationary_wick_pair hν he hs ht]
  push_cast
  unfold Q C P R
  unfold recordCov at l m o
  have q := site_site_cov hν he hs i j t
  unfold recordCov at q
  rw [q,l,m,o,record_d_reflected hν he hs hb,record_d_pair hν he hs ha]
  ring

end
end SlabHeat3D
