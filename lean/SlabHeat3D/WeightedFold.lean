import SlabHeat3D.QuadraticSlice
import SlabHeat3D.FoldCharge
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

/-- The t in z²t exp(-zt) cancels the denominator of (37) before
taking the L¹ estimate. -/
theorem weighted_slice_le {t u z : ℝ} (ht : 0<t) (hu : 0≤u) (hz : 0<z) :
    ‖(recordWeight z t:ℂ)*quadraticSlice U K t u‖≤
      (18*z^2/4)*foldCharge U K t u := by
  rw [quadratic_slice_fold hν he hs ht hu,foldCharge,mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ij _ => ?_)
  have e : Real.exp (-z*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have p : 0≤recordWeight z t := by unfold recordWeight; positivity
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg p,abs_of_pos ht,positionSquare]
  norm_num
  unfold recordWeight
  calc
    _ ≤ z^2*t*1*(18*‖nativeTwoTime U K⁻¹ u (.inl ij.1) (.inl ij.2)‖^2*
        (‖internalFold U ij (t-u)‖/(4*t))) := by
      gcongr
    _ = _ := by field_simp

theorem weighted_time_le {t b z : ℝ} (ht : 0<t) (hb : t≤b) (hz : 0<z)
    (i : IntegrableOn (foldCharge U K t) (Set.Ioc 0 b)) :
    ‖(recordWeight z t:ℂ)*timeQuadratic U K t‖≤
      (18*z^2/4)*(∫ u in Set.Ioc 0 b,foldCharge U K t u) := by
  have p : 0≤18*z^2/4 := by positivity
  have l : Set.Ioc 0 t ⊆ Set.Ioc 0 b := Set.Ioc_subset_Ioc_right hb
  have j := setIntegral_mono_set i (ae_of_all _ (fun u => fold_charge_nonneg U K t u))
    (ae_of_all _ (fun _ h => l h))
  rw [time_quadratic_slice hν he hs ht,←integral_const_mul (recordWeight z t : ℂ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left j p)
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le ((i.mono_set l).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact weighted_slice_le hν he hs ht hu.1.le hz

end
end SlabHeat3D
