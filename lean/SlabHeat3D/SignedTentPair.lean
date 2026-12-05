import SlabHeat3D.InternalPrimitive
import SlabHeat3D.TentFold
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
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

def signedTentPair (W : Root) (i j : I) (t u : ℝ) (z : ℝ × ℝ) :=
  recordTimeWeight t (u,z)*(recordD W z.1 i*recordD W z.2 j)

theorem signed_tent_integrable (i j : I) {t : ℝ} (ht : 0<t) (u : ℝ) :
    Integrable (signedTentPair U i j t u) outerTimes := by
  have k := (record_d_integrable hν he hs i).mul_prod (record_d_integrable hν he hs j)
  have m : Measurable (fun z => recordTimeWeight t (u,z)) := by
    unfold recordTimeWeight recordTent
    fun_prop
  refine k.norm.mono' (m.aestronglyMeasurable.mul k.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  have p := tent_range ht (u+(z.1+z.2))
  simp only [signedTentPair,recordTimeWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg p.1]
  exact mul_le_of_le_one_left (by positivity) p.2

private theorem signed_ramp (i j : I) {t u a b : ℝ} (ht : 0<t) (hu : 0≤u)
    (ha : 0≤a) (hb : 0≤b) :
    signedTentPair U i j t u (a,b)=
      rampKernel (t-u) (internalSlope U i) (internalSlope U j) a b/(4*(t:ℂ)) := by
  have e : recordTent t (u+(a+b))=max 0 (t-u-a-b)/t := by
    rw [recordTent,abs_of_nonneg (by linarith : 0≤u+(a+b)),
      show 1-(u+(a+b))/t=(t-u-a-b)/t from by field_simp; ring]
    rcases le_total 0 (t-u-a-b) with h|h
    · rw [max_eq_right h,max_eq_right (div_nonneg h ht.le)]
    · rw [max_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h ht.le),zero_div]
  rw [signedTentPair,recordTimeWeight,rampKernel,(internal_adjoint hν he hs i ha).2,
    (internal_adjoint hν he hs j hb).2]
  dsimp only
  rw [e]
  push_cast
  have k : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  field_simp
  ring

/-- R5 (37), with sign and the zero extension even for u ≥ t. -/
theorem signed_tent_fold (i j : I) {t u : ℝ} (ht : 0<t) (hu : 0≤u) :
    (∫ z,signedTentPair U i j t u z ∂outerTimes)=
      positiveFold (internalPrimitive U i) (internalPrimitive U j) (t-u)/(4*(t:ℂ)) := by
  letI : SFinite positiveTimes := by unfold positiveTimes; infer_instance
  have p : ∀ᵐ a ∂positiveTimes,0≤a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h
  rw [outerTimes,integral_prod _ (signed_tent_integrable hν he hs i j ht u),
    ←ramp_fold (internal_derivative hν he hs i) (internal_derivative hν he hs j)
      (internal_slope_continuous _ _) (internal_slope_continuous _ _)
      (internal_zero hν he hs i) (internal_zero hν he hs j),←integral_div]
  apply integral_congr_ae
  filter_upwards [p] with a ha
  rw [←integral_div]
  exact integral_congr_ae (p.mono fun b hb => signed_ramp hν he hs i j ht hu ha hb)

end
end SlabHeat3D
