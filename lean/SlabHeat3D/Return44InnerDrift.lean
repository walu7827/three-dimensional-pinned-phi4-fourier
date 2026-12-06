import SlabHeat3D.Return44SameTrace
import SlabHeat3D.Return44EdgeDerivative
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ

open Matrix
local notation "Sq" => Matrix J J ℂ

/-- The paper's physical drift, expressed in the inverse energy chart. -/
def drift44 (W : Root) : Sq :=
  complexChart W⁻¹*(energyDriftMatrix W).map Complex.ofReal*complexChart W

def driftPair44 (W : Root) (D : Sq) : Sq := drift44 W*D+D*(drift44 W)ᵀ

theorem native44_deriv (A : Quad) (j : Fin 4) (i : S) (b : J) (t : ℝ) :
    HasDerivAt (fun s => native44 U A s j i b) ((native44 U A t j i ᵥ* drift44 U) b) t := by
  have d := HasDerivAt.fun_sum (u:=univ) (fun a _ =>
    (labelled44_deriv U A j i a t).mul_const (complexChart U a b))
  apply d.congr_deriv
  rw [native44,drift44,←vecMul_vecMul,←vecMul_vecMul,
    vecMul_vecMul (fourLabelRows U A t i j) (complexChart U) (complexChart U⁻¹),
    short_chart_cancel _ _ (physical_energy_root_inverse hν zero_le_one he hs).2.1,vecMul_one]
  simp only [vecMul,dotProduct,Matrix.map_apply,mul_comm (fourLabelRows _ _ _ _ _ _)]

theorem innerPair44_matrix (D : Sq) (Y Z : Rows) (i : S) :
    innerPair44 D Y Z i=Y i ⬝ᵥ D *ᵥ Z i := by
  simp only [innerPair44,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem innerPair44_deriv (D : Sq) (A : Quad) (j k : Fin 4) (i : S) (t : ℝ) :
    HasDerivAt (fun s => innerPair44 D (native44 U A s j) (native44 U A s k) i)
      (innerPair44 (driftPair44 U D) (native44 U A t j) (native44 U A t k) i) t := by
  let Y := native44 U A t j
  let Z := native44 U A t k
  have d := HasDerivAt.fun_sum (u:=univ) (fun a _ => HasDerivAt.fun_sum (u:=univ)
    (fun b _ => ((native44_deriv hν he hs A j i a t).const_mul (D a b)).fun_mul
      (native44_deriv hν he hs A k i b t)))
  apply d.congr_deriv
  simp only [sum_add_distrib]
  change innerPair44 D (fun i => Y i ᵥ* drift44 U) Z i+
    innerPair44 D Y (fun i => Z i ᵥ* drift44 U) i=innerPair44 (driftPair44 U D) Y Z i
  rw [innerPair44_matrix,innerPair44_matrix,innerPair44_matrix,driftPair44,add_mulVec,
    dotProduct_add,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec (Y i) (drift44 U),
    mulVec_transpose]

theorem innerPair44_cont (W : Root) (D A : Quad) (j k : Fin 4) (i : S) :
    Continuous (fun t => innerPair44 D (native44 W A t j) (native44 W A t k) i) :=
  continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
    (continuous_const.mul (native44_cont W A j i a)).mul (native44_cont W A k i b)

end
end SlabHeat3D.EulerSum
