import SlabHeat3D.RecordSiteRows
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

theorem record_cross_brackets (a b t : ℝ) (i j : I) :
    let C := nativeTwoTime U K⁻¹ t
    let P := instantRecord U a
    let R := (reverseColumns (instantRecord U b))ᵀ
    let v := recordRow U a i
    let w := reflectedRow (recordRow U b j)
    (recordCov U t v w:ℂ)=(P*C*R) (.inr i) (.inr j) ∧
    (recordCov U t (siteTestRow i) w:ℂ)=(C*R) (.inl i) (.inr j) ∧
    (recordCov U t v (siteTestRow j):ℂ)=(P*C) (.inr i) (.inl j) := by
  intro C P R v w
  have l (k : J) : (v k:ℂ)=P (.inr i) k := record_row_cast _ _ _ _
  have r (k : J) : (w k:ℂ)=R k (.inr j) := by
    simp [w,R,reflectedRow,record_row_cast,reverseColumns]
  refine ⟨?_,?_,?_⟩
  · rw [record_cov_native hν he hs]
    simp only [Matrix.mul_apply,sum_mul,l,r,C]
    rw [sum_comm]
  · rw [site_record_cov hν he hs,Matrix.mul_apply]
    simp only [r,C]
  · rw [record_cov_native hν he hs,Matrix.mul_apply]
    simp [siteTestRow,Pi.single_apply,apply_ite,l,C]

end
end SlabHeat3D
