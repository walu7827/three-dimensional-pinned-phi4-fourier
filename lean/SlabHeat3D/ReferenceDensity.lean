import SlabHeat3D.PhaseChart
import SlabHeat3D.NormalDensity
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

def referencePosition (V : Matrix I I ℝ) : Measure (Field n M) :=
  volume.withDensity (fun q => ENNReal.ofReal (V.det*unitWeight (V *ᵥ q)))

def referenceGibbs (V : Matrix I I ℝ) : Measure (Phase n M) :=
  (referencePosition V).prod (slabMomenta n M)

def referenceLaw (V : Matrix I I ℝ) : Measure (PreparedSample n M) :=
  (referenceGibbs V).prod (bathLaw M)

def physicalSample (V : Matrix I I ℝ) (w : DriveSample n M) : PreparedSample n M :=
  (decodePhase V⁻¹ (fun j => w.1 j),w.2)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

theorem reference_position_map :
    MeasurePreserving (fun q => U⁻¹ *ᵥ q) (slabMomenta n M) (referencePosition U) := by
  have d : 0<(U).det := (physical_energy_root_posDef hν hg he hs).det_pos
  have a : (U⁻¹).det=(U).det⁻¹ := by
    have k := congrArg Matrix.det (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).1
    rw [det_mul,det_one] at k
    exact eq_inv_of_mul_eq_one_left k
  have b := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (U⁻¹).det≠0 by rw [a]; exact inv_ne_zero d.ne')
  rw [a,inv_inv,abs_of_pos d] at b
  let f := fun q => U⁻¹ *ᵥ q
  let g := fun q => ENNReal.ofReal (unitWeight (U *ᵥ q))
  have m : Measurable f := (U⁻¹).mulVecLin.toContinuousLinearMap.continuous.measurable
  have h : Measurable g :=
    (unit_weight_continuous.comp (U).mulVecLin.toContinuousLinearMap.continuous).measurable.ennreal_ofReal
  have e : (fun x => g (f x))=(fun x : Field n M => ENNReal.ofReal (unitWeight x)) := by
    funext x
    unfold f g
    rw [mulVec_mulVec,(physical_energy_root_inverse hν hg he hs).2.1,one_mulVec]
  refine ⟨m,?_⟩
  change (slabMomenta n M).map f=_
  rw [slabMomenta,unit_normal_density,←e,map_weight volume m h,
    show volume.map f=ENNReal.ofReal (U).det • volume from b,withDensity_smul_measure,
    ←withDensity_smul _ h,referencePosition]
  congr 1
  funext q
  exact (ENNReal.ofReal_mul d.le).symm

theorem reference_gibbs_map :
    MeasurePreserving (fun x : EuclideanSpace ℝ J => decodePhase U⁻¹ (fun j => x j))
      (energyNormal J) (referenceGibbs U) :=
  ((reference_position_map (n:=n) (M:=M) hν hg he hs).prod
    (MeasurePreserving.id (slabMomenta n M))).comp (split_energy_normal (ι:=I))

theorem reference_sample_map :
    MeasurePreserving (physicalSample U) (driveLaw n M) (referenceLaw U) :=
  (reference_gibbs_map (n:=n) (M:=M) hν hg he hs).prod (MeasurePreserving.id (bathLaw M))

theorem reference_density :
    referenceGibbs U=volume.withDensity (fun x : Phase n M =>
      ENNReal.ofReal ((U).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)*
        Real.exp (-(x.1 ⬝ᵥ (H₀ *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2))) := by
  have d : 0<(U).det := (physical_energy_root_posDef hν hg he hs).det_pos
  have sym : (U)ᵀ=U := by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef (n:=n) (M:=M) hν hg he hs).isHermitian.eq
  have m := (unit_weight_continuous.comp (U).mulVecLin.toContinuousLinearMap.continuous)
  have a : Measurable (fun q => ENNReal.ofReal ((U).det*unitWeight (U *ᵥ q))) :=
    (continuous_const.mul m).measurable.ennreal_ofReal
  rw [referenceGibbs,referencePosition,slabMomenta,unit_normal_density,
    prod_withDensity a unit_weight_continuous.measurable.ennreal_ofReal]
  congr 1
  funext x
  rw [←ENNReal.ofReal_mul (mul_nonneg d.le (unit_weight_pos _).le)]
  have e : (U *ᵥ x.1) ⬝ᵥ (U *ᵥ x.1)=x.1 ⬝ᵥ (H₀ *ᵥ x.1) := by
    rw [dotProduct_mulVec,←mulVec_transpose,sym,mulVec_mulVec,
      physical_energy_root_square,dotProduct_comm]
  unfold unitWeight
  rw [e,neg_add,add_div,Real.exp_add,pow_mul']
  congr 1
  ring


end
end SlabHeat3D
