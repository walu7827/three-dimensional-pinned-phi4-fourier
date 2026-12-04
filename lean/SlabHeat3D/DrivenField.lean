import SlabHeat3D.NormalProduct
import SlabHeat3D.EnergyNormal
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "P" => LagPoint n M

abbrev DriveSample (n M : ℕ) := EuclideanSpace ℝ (SlabCoord (Site n M)) × BathSample M

def driveLaw (n M : ℕ) [NeZero M] : Measure (DriveSample n M) :=
  (energyNormal (SlabCoord (Site n M))).prod (bathLaw M)

instance drive_probability : IsProbabilityMeasure (driveLaw n M) := by
  unfold driveLaw
  infer_instance

def driveField (V : Matrix I I ℝ) (w : DriveSample n M) (a : P) :=
  energyRead (initialReading V a.1 a.2) w.1+drivenPosition V a.2 a.1 w.2

theorem drive_continuous (V : Matrix I I ℝ) (w : DriveSample n M) (i : I) :
    Continuous (fun t => driveField V w (t,i)) := by
  have c : Continuous (fun t => initialReading V t i) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative V _ t).continuousAt
  apply Continuous.add
  · exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp c).mul continuous_const
  exact continuous_const.mul (continuous_finset_sum _ fun o _ => driven_port_continuous V i o w.2)

theorem drive_joint_measurable (V : Matrix I I ℝ) (i : I) :
    Measurable (fun z : ℝ × DriveSample n M => driveField V z.2 (z.1,i)) :=
  measurable_uncurry_of_continuous_of_measurable
    (u:=fun t w => driveField V w (t,i)) (fun w => drive_continuous V w i)
    (fun _ => ((energy_read_continuous _).measurable.comp measurable_fst).add
      ((driven_measurable V i).of_uncurry_left.comp measurable_snd))

variable {ι : Type*} [Fintype ι]

theorem noise_block (V : Matrix I I ℝ) (a : ι → P) (ha : ∀ k, 0≤(a k).1) :
    NormalBlock (bathLaw M) (fun k => drivenPosition V (a k).2 (a k).1) where
  meas := fun _ => (driven_measurable V _).of_uncurry_left
  mem := fun k => driven_mem V _ (ha k)
  zero := fun k => driven_mean V _ (ha k)
  gaussian := driven_gaussian V _ _ ha

theorem drive_block (V : Matrix I I ℝ) (a : ι → P) (ha : ∀ k, 0≤(a k).1) :
    NormalBlock (driveLaw n M) (fun k w => driveField V w (a k)) :=
  (energy_normal_block (fun k => initialReading V (a k).1 (a k).2)).independent_sum
    (noise_block V a ha)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

theorem lag_normal_block (a : ι → P) : NormalBlock Λ (fun k x => x (a k)) := by
  classical
  let s := Finset.univ.image a
  let j : ι → s := fun k => ⟨a k,Finset.mem_image_of_mem _ (mem_univ k)⟩
  let G := coordinateFamily (lagBlock U s)
  have m (k : ι) : HasGaussianLaw (fun x => x (a k)) Λ :=
    gaussian_pull (EuclideanSpace.proj (𝕜:=ℝ) (j k)).continuous.measurable
      (G.law (EuclideanSpace.proj (j k))) (lag_sample_map hν hg he hs s)
  refine ⟨fun k => measurable_pi_apply _,fun k => (m k).memLp (by norm_num),
    fun k => (field_mean hν hg he hs _).2,?_⟩
  intro c
  let L : EuclideanSpace ℝ s →L[ℝ] ℝ :=
    { toFun := fun x => ∑ k, c k*x (j k)
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]
      cont := by fun_prop }
  exact gaussian_pull L.continuous.measurable (G.law L) (lag_sample_map hν hg he hs s)

theorem drive_finite_law (a : ι → P) (ha : ∀ k, 0≤(a k).1) :
    (driveLaw n M).map (fun w k => driveField U w (a k))=(Λ).map (fun x k => x (a k)) := by
  apply (drive_block U a ha).map_eq (lag_normal_block hν hg he hs a)
  intro k l
  exact ((energy_normal_block (fun k => initialReading U (a k).1 (a k).2)).independent_pair
    (noise_block U a ha) k l).trans (by
      rw [energy_read_pair]
      exact (field_driven_covariance hν hg he hs _ _ (ha k) (ha l)).symm)


end
end SlabHeat3D
