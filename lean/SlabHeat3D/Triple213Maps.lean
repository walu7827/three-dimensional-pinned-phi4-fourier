import SlabHeat3D.Weak213Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {k : ℕ}
local notation "X" => ComplexSlots J (k+3)
local notation "E" => (I → ComplexSlots J k)
local notation "V" => slabVolume n M

/-- The two returned position rows share their site. The remaining
new row has the offset and component of the fixed approximation. -/
def marked213 (F : Matrix I I ℝ) (y : I → I) (c : Bool) : E →L[ℝ] X :=
  let f : E →ₗ[ℂ] X :=
    { toFun := mixedSlots (lagRow44 F false) (lagRow44 F c ∘ y)
      map_add' := by
        intro u v
        funext j
        simp only [mixedSlots,Finset.sum_apply,attachLeg,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro z u
        funext j
        simp only [mixedSlots,Finset.sum_apply,attachLeg,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sum,mul_left_comm z] }
  (symMap196.comp f).toContinuousLinearMap.restrictScalars ℝ

def triangle213Map (F : Matrix I I ℝ) (R : ℝ) : X →L[ℝ] X :=
  have h : MemLp (trianglePhase R 0) 2 (volume.restrict (Icc (0:ℝ) R)) := by
    have v : Continuous (trianglePhase R 0) := by unfold trianglePhase portPhase; fun_prop
    rw [memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable]
    exact (v.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  let f : X →ₗ[ℂ] X :=
    { toFun := layerIntegral F R (trianglePhase R 0)
      map_add' := by
        intro u v
        simpa [Fin.sum_univ_two] using layer_sum F h ![u,v]
      map_smul' := layer_smul F h }
  f.toContinuousLinearMap.restrictScalars ℝ

/-- Zero frequency in (178) gives the exact difference used in (213). -/
def average213 (F : Matrix I I ℝ) (R : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + (harmonicOperator F (k+2)).comp (triangle213Map F R)

theorem average_eq213 (F : Matrix I I ℝ) (hr : 0<R) (x : X) :
    average213 F R x=layerMean F R 0 x := by
  have e := triangle_generator F hr 0 x
  simp only [Complex.ofReal_zero,zero_mul,zero_smul,add_zero] at e
  change x+harmonicAction F (layerIntegral F R (trianglePhase R 0) x)=_
  rw [e]
  abel

/-- Square sum of all tails, divided by the physical volume. -/
def tailSize213 (x : E) := stack194 (fun i => layerSize (x i))

theorem tail_sq213 (x : E) : tailSize213 x^2=(∑ i,cMass (x i))/V := stack_layer194 x

end
end SlabHeat3D.EulerSum
