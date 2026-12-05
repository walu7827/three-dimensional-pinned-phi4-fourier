import SlabHeat3D.InternalMass
import SlabHeat3D.FoldMass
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

def positionSquare (W H : Root) (u : ℝ) (ij : I × I) :=
  ‖nativeTwoTime W H⁻¹ u (.inl ij.1) (.inl ij.2)‖^2

theorem position_square_continuous (ij : I × I) :
    Continuous (fun u => positionSquare U K u ij) := by
  unfold positionSquare
  simp_rw [native_short_cov hν he hs]
  exact (short_cov_continuous _ _ _ _).norm.pow 2

theorem position_square_mass {u : ℝ} (hu : 0≤u) :
    (∑ ij,positionSquare U K u ij)≤V*((1+1/ν)^2)^2 := by
  have h := pair_slice_length (by positivity)
    (native_two_time_bound (n:=n) (M:=M) hν he hs hu) false false
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (c_mass_nonneg _),mul_pow,Real.sq_sqrt (slab_volume_pos (n:=n) (M:=M)).le] at e
  exact e

def internalFold (W : Root) (ij : I × I) :=
  positiveFold (internalPrimitive W ij.1) (internalPrimitive W ij.2)

theorem internal_fold_mass (ij : I × I) :
    Integrable (internalFold U ij) volume ∧
    (∫ r,‖internalFold U ij r‖)≤(1/(2*ν^2))^2 := by
  obtain ⟨i,h⟩ := internal_primitive_mass hν he hs ij.1
  obtain ⟨j,k⟩ := internal_primitive_mass hν he hs ij.2
  obtain ⟨m,p⟩ := positive_fold_mass i j
  exact ⟨m,p.trans (by rw [pow_two]; exact mul_le_mul h k (integral_nonneg fun _ => norm_nonneg _) (by positivity))⟩

theorem internal_fold_measurable (W : Root) (ij : I × I) : Measurable (internalFold W ij) := by
  have c (i : I) : Continuous (internalPrimitive W i) := contact_pair_continuous _ _ _
  have m (i : I) := (c i).measurable.indicator (measurableSet_Ioi (a:=(0:ℝ)))
  rw [internalFold,positiveFold,posConvolution_eq_convolution_indicator _ _ _ volume]
  change Measurable (fun r => ∫ a,(Set.Ioi (0:ℝ)).indicator (internalPrimitive W ij.1) a*
    (Set.Ioi (0:ℝ)).indicator (internalPrimitive W ij.2) (r-a))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((m ij.1).comp measurable_snd).mul ((m ij.2).comp
    (measurable_fst.sub measurable_snd))).stronglyMeasurable

end
end SlabHeat3D
