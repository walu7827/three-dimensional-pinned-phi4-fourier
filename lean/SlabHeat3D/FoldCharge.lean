import SlabHeat3D.PositionSquareMass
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

/-- R5 (38) after the exponential is bounded by one. Here t still
ranges over the real line for the translated L¹ estimate. -/
def foldCharge (W H : Root) (t u : ℝ) :=
  ∑ ij,positionSquare W H u ij*‖internalFold W ij (t-u)‖

theorem fold_charge_nonneg (W H : Root) (t u : ℝ) : 0≤foldCharge W H t u :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)

private theorem shifted_mass (u : ℝ) :
    Integrable (fun t => foldCharge U K t u) volume ∧
    (∫ t,foldCharge U K t u)≤
      (∑ ij,positionSquare U K u ij)*(1/(2*ν^2))^2 := by
  have i (ij : I × I) : Integrable
      (fun t => positionSquare U K u ij*‖internalFold U ij (t-u)‖) volume :=
    (((internal_fold_mass hν he hs ij).1.norm.comp_sub_right u).const_mul _)
  unfold foldCharge
  refine ⟨integrable_finset_sum _ (fun ij _ => i ij),?_⟩
  rw [integral_finset_sum _ (fun ij _ => i ij),sum_mul]
  apply sum_le_sum
  intro ij _
  rw [integral_const_mul,integral_sub_right_eq_self (fun t => ‖internalFold U ij t‖)]
  exact mul_le_mul_of_nonneg_left (internal_fold_mass hν he hs ij).2 (sq_nonneg _)

theorem fold_charge_mass {b : ℝ} (hb : 0≤b) :
    Integrable (Function.uncurry (foldCharge U K))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc 0 b))) ∧
    (∫ t,∫ u in Set.Ioc 0 b,foldCharge U K t u)≤
      b*(V*((1+1/ν)^2)^2*(1/(2*ν^2))^2) := by
  let L := V*((1+1/ν)^2)^2*(1/(2*ν^2))^2
  have m : Measurable (Function.uncurry (foldCharge U K)) := by
    apply Finset.measurable_fun_sum
    intro ij _
    exact ((position_square_continuous hν he hs ij).measurable.comp measurable_snd).mul
      (((internal_fold_measurable U ij).comp (measurable_fst.sub measurable_snd)).norm)
  have p : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Set.Ioc 0 b),
      (∫ t,foldCharge U K t u)≤L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (shifted_mass hν he hs u).2.trans
      (mul_le_mul_of_nonneg_right (position_square_mass hν he hs hu.1.le) (sq_nonneg _))
  have c : Integrable (fun _ => L) ((volume : Measure ℝ).restrict (Set.Ioc 0 b)) :=
    integrable_const _
  have i : Integrable (fun u => ∫ t,foldCharge U K t u)
      (volume.restrict (Set.Ioc 0 b)) := by
    refine c.mono' m.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
    filter_upwards [p] with u hu
    rwa [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun t => fold_charge_nonneg _ _ t u)]
  have j := (integrable_prod_iff' m.aestronglyMeasurable).2
    ⟨ae_of_all _ (fun u => (shifted_mass hν he hs u).1),by
      simpa only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (fold_charge_nonneg _ _ _ _)] using i⟩
  refine ⟨j,?_⟩
  rw [integral_integral_swap j]
  refine (integral_mono_ae i c p).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul]

end
end SlabHeat3D
