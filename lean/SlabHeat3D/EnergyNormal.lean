import SlabHeat3D.NormalBlock
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

def energyNormal (J : Type*) [Fintype J] [DecidableEq J] : Measure (EuclideanSpace ℝ J) :=
  multivariateGaussian 0 (1 : Matrix J J ℝ)

instance energyNormal_probability : IsProbabilityMeasure (energyNormal J) := by
  unfold energyNormal
  infer_instance

def energyRead (v : J → ℝ) (x : EuclideanSpace ℝ J) := ∑ j, v j*x j

omit [DecidableEq J] in
theorem energy_read_continuous (v : J → ℝ) : Continuous (energyRead v) := by
  unfold energyRead
  fun_prop

theorem energy_read_pair (v w : J → ℝ) :
    (∫ x, energyRead v x*energyRead w x ∂energyNormal J)=v ⬝ᵥ w := by
  let G := coordinateFamily (1 : Matrix J J ℝ)
  have m (j : J) : MemLp (fun x : EuclideanSpace ℝ J => x j) 2 (energyNormal J) :=
    (G.law (EuclideanSpace.proj j)).memLp (by norm_num)
  have e (i j : J) : (∫ x, x i*x j ∂energyNormal J)=(1 : Matrix J J ℝ) i j :=
    coordinate_pair Matrix.PosSemidef.one i j
  unfold energyRead
  rw [linear_pair m m]
  simp [e,Matrix.one_apply,dotProduct]

theorem energy_normal_block (v : ι → J → ℝ) : NormalBlock (energyNormal J)
    (fun i => energyRead (v i)) := by
  let G := coordinateFamily (1 : Matrix J J ℝ)
  have m (j : J) : MemLp (fun x : EuclideanSpace ℝ J => x j) 2 (energyNormal J) :=
    (G.law (EuclideanSpace.proj j)).memLp (by norm_num)
  have e (j : J) : (∫ x, x j ∂energyNormal J)=0 := G.mean (EuclideanSpace.proj j)
  refine ⟨fun i => (energy_read_continuous _).measurable,
    fun i => memLp_finset_sum _ (fun j _ => (m j).const_mul _),?_,?_⟩
  · intro i
    unfold energyRead
    rw [integral_finset_sum _ (fun j _ => ((m j).integrable (by norm_num)).const_mul _)]
    simp_rw [integral_const_mul,e,mul_zero,Finset.sum_const_zero]
  intro c
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ :=
    { toFun := fun x => ∑ i, c i*energyRead (v i) x
      map_add' := by intros; simp [energyRead,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [energyRead,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      cont := continuous_finset_sum _ fun i _ => continuous_const.mul (energy_read_continuous _) }
  exact G.law L


end
end SlabHeat3D
