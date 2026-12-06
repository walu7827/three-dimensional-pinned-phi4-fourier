import SlabHeat3D.InternalRecord
import SlabHeat3D.ReferenceRecordPair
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

def quadraticKernel (W H : Root) (z : ℝ × ℝ × ℝ) :=
  quadraticSiteSum W (nativeTwoTime W H⁻¹ z.1) z.2.1 z.2.2

theorem quadratic_kernel_integrable (t : ℝ) :
    Integrable (quadraticKernel U K) (quarticTimes t) := by
  unfold quadraticKernel quadraticSiteSum
  apply integrable_finset_sum
  intro ij _
  let c := fun u => nativeTwoTime U K⁻¹ u (.inl ij.1) (.inl ij.2)
  have h : Continuous c := by
    unfold c
    simp_rw [native_short_cov hν he hs]
    exact short_cov_continuous _ _ _ _
  have i : IntegrableOn (fun u => c u^2) (Set.Ioc 0 t) volume := ((h.pow 2).integrableOn_Icc (a:=0) (b:=t)).mono_set Set.Ioc_subset_Icc_self
  have j := ((record_d_integrable hν he hs ij.1).const_mul (18:ℂ)).mul_prod
    (record_d_integrable hν he hs ij.2)
  have k := i.mul_prod j
  apply k.congr
  exact ae_of_all _ fun z => mul_comm _ _

def recordTimeWeight (t : ℝ) (z : ℝ × ℝ × ℝ) : ℂ :=
  recordTent t (z.1+(z.2.1+z.2.2))

theorem quadratic_tent_integrable {t : ℝ} (ht : 0<t) :
    Integrable (fun z => recordTimeWeight t z*quadraticKernel U K z) (quarticTimes t) := by
  have i := quadratic_kernel_integrable (n:=n) (M:=M) hν he hs t
  have m : Measurable (recordTimeWeight t) := by
    unfold recordTimeWeight recordTent
    fun_prop
  refine i.norm.mono' (m.aestronglyMeasurable.mul i.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  have h := tent_range ht (z.1+(z.2.1+z.2.2))
  dsimp only [recordTimeWeight]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

end
end SlabHeat3D
