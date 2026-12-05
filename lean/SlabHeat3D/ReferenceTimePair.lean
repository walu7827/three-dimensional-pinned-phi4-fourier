import SlabHeat3D.QuadraticKernel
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

def weightedReference (W : Root) (c : Field n M) (t : ℝ) (z : ℝ × ℝ × ℝ) :=
  recordTimeWeight t z*referenceRecordPair W c z.2.1 z.2.2 z.1

def timeQuadratic (W H : Root) (t : ℝ) :=
  ∫ z,recordTimeWeight t z*quadraticKernel W H z ∂quarticTimes t

theorem reference_time_pair {t : ℝ} (ht : 0<t) :
    Integrable (weightedReference U vH t) (quarticTimes t) ∧
    (∫ z,weightedReference U vH t z ∂quarticTimes t)=
      (V:ℂ)*frequencyMean (recordInner U K) t+timeQuadratic U K t := by
  obtain ⟨i,h⟩ := raw_quartic_identity (n:=n) (M:=M) hν he hs ht
  have j := quadratic_tent_integrable (n:=n) (M:=M) hν he hs ht
  have e : weightedReference U vH t=ᵐ[quarticTimes t] fun z =>
      rawQuarticKernel U K t z+recordTimeWeight t z*quadraticKernel U K z := by
    filter_upwards [record_times_nonneg t] with z hz
    rw [weightedReference,(reference_record_pair hν he hs hz.2.1 hz.2.2 hz.1).2,mul_add]
    rfl
  refine ⟨(i.add j).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_add i j,←h]
  rfl

end
end SlabHeat3D
