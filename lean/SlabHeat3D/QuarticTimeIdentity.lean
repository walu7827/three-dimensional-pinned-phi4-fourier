import SlabHeat3D.RecordLegIntegral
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
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
def quarticTimes (t : ℝ) :=
  ((volume : Measure ℝ).restrict (Set.Ioc 0 t)).prod outerTimes

def quarticKernel (W H : Root) (z : ℝ × ℝ × ℝ) :=
  mixedRecord (nativeTwoTime W H⁻¹ z.1)
    (instantRecord W z.2.1) (instantRecord W z.2.2)

def timeQuartic (W H : Root) (t : ℝ) :=
  ∫ z,(recordTent t (z.1+(z.2.1+z.2.2)):ℂ)*quarticKernel W H z ∂quarticTimes t

theorem quartic_kernel_integrable (t : ℝ) :
    Integrable (quarticKernel U K) (quarticTimes t) := by
  have c (i j : J) : Continuous (fun u => nativeTwoTime U K⁻¹ u i j) := by
    simp_rw [native_short_cov hν he hs]
    exact short_cov_continuous _ _ _ _
  have a (r) : Continuous (fun u => recordCoefficient (nativeTwoTime U K⁻¹ u) r) := by
    unfold recordCoefficient
    dsimp only
    fun_prop
  have i (r) : Integrable (fun u => recordCoefficient (nativeTwoTime U K⁻¹ u) r)
      (volume.restrict (Set.Ioc 0 t)) :=
    ((a r).integrableOn_Icc (a:=0) (b:=t)).mono_set Set.Ioc_subset_Icc_self
  unfold quarticKernel mixedRecord
  apply integrable_finset_sum
  intro r _
  exact (i r).mul_prod ((instant_integrable hν he hs _ _).mul_prod
    (instant_integrable hν he hs _ _))

private theorem frequency_slice {t : ℝ} (ht : 0<t) (l : ℝ) :
    (∫ z,portPhase (l/t) (z.1+(z.2.1+z.2.2))*quarticKernel U K z ∂quarticTimes t)=
      recordInner U K t l := by
  letI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  have i : Integrable (fun z => portPhase (l/t) (z.1+(z.2.1+z.2.2))*quarticKernel U K z)
      (quarticTimes t) :=
    phase_times_integrable (quartic_kernel_integrable hν he hs t) measurable_const (by fun_prop)
  rw [quarticTimes] at i ⊢
  rw [integral_prod _ i,recordInner,intervalIntegral.integral_of_le ht.le]
  apply integral_congr_ae
  filter_upwards with u
  simp only [quarticKernel,mixed_phase_split,integral_const_mul,mixed_phase_integral hν he hs]

/-- R1 (4), first two terms, in independent (u,a,b) coordinates to
R5 (40) at fixed t. The tent removes a+b+u>t. Both actual signed
momentum rows are integrated against the very same λ/t. -/
theorem quartic_time_identity {t : ℝ} (ht : 0<t) :
    Integrable (fun z => (recordTent t (z.1+(z.2.1+z.2.2)):ℂ)*quarticKernel U K z)
      (quarticTimes t) ∧
    timeQuartic U K t=frequencyMean (recordInner U K) t := by
  letI : SFinite (quarticTimes t) := by
    unfold quarticTimes outerTimes positiveTimes
    infer_instance
  have a := tent_exchange ht (s:=fun z : ℝ × ℝ × ℝ => z.1+(z.2.1+z.2.2))
    (by fun_prop) (quartic_kernel_integrable (n:=n) (M:=M) hν he hs t)
  exact ⟨a.1,a.2.trans (integral_congr_ae (ae_of_all _ (frequency_slice hν he hs ht)))⟩

end
end SlabHeat3D
