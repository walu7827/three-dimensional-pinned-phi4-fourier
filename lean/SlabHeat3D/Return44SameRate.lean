import SlabHeat3D.Return44InnerDrift
import SlabHeat3D.TriangleGenerator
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

local notation "Quad" => J → J → ℂ

local notation "Sq" => Matrix J J ℂ

/-- j,k designate the exchanged pair, y,z the two remaining labels. -/
def product44 (W : Root) (A : Quad) (j k : Fin 4) (i l : S) (t : ℝ) :=
  rowJoin (native44 W A t j) (cov44 W) i l*rowJoin (native44 W A t k) (cov44 W) i l

def rate44 (W : Root) (D A : Quad) (j k y z : Fin 4) (l : S) (t : ℝ) :=
  ∑ i,innerPair44 D (native44 W A t y) (native44 W A t z) i*
    exchange44 (native44 W A t j) (native44 W A t k) (cov44 W) i l

def primitive44 (W : Root) (D A : Quad) (j k y z : Fin 4) (l : S) (t : ℝ) :=
  ∑ i,innerPair44 D (native44 W A t y) (native44 W A t z) i*product44 W A j k i l t

/-- R14 (126), without dividing the two-point difference by ε².
The statement also applies directly with D = H_* when ε is positive. -/
theorem r14_126 (D A : Quad) (j k y z : Fin 4) (l : S) (t : ℝ) :
    rate44 U D A j k y z l t=
      -(∑ i,innerPair44 D (native44 U A t y) (native44 U A t z) i*
        deriv (product44 U A j k i l) t) := by
  have h (i) : deriv (product44 U A j k i l) t=
      -exchange44 (native44 U A t j) (native44 U A t k) (cov44 U) i l :=
    (exchange44_deriv hν he hs A j k i l t).deriv
  simp only [rate44,h,mul_neg,sum_neg_distrib,neg_neg]

theorem rate44_native (D A : Quad) (t : ℝ) (x y : J) :
    sameTrace44 D true (slots44 U A t 1) x y=
      9*((∑ l,pos44 l x*pos44 l y*rate44 U D A 0 0 0 3 l t)+
         (∑ l,pos44 l x*pos44 l y*rate44 U D A 0 3 0 0 l t)) := by
  rw [same44_native hν he hs,same44_remaining,same44_remaining]
  rfl

theorem primitive44_deriv (D : Sq) (A : Quad) (j k y z : Fin 4) (l : S) (t : ℝ) :
    HasDerivAt (primitive44 U D A j k y z l)
      (primitive44 U (driftPair44 U D) A j k y z l t-rate44 U D A j k y z l t) t := by
  have d := HasDerivAt.fun_sum (u:=univ) (fun i _ =>
    (innerPair44_deriv hν he hs D A y z i t).fun_mul (exchange44_deriv hν he hs A j k i l t))
  apply d.congr_deriv
  simp only [primitive44,product44,rate44,mul_neg,←sub_eq_add_neg,sum_sub_distrib]

theorem rate44_cont (W : Root) (D A : Quad) (j k y z : Fin 4) (l : S) :
    Continuous (rate44 W D A j k y z l) := by
  have a := native44_cont W A
  refine continuous_finset_sum _ fun i _ => (innerPair44_cont W D A y z i).mul ?_
  simp only [exchange44,returnMomentum,rowJoin]
  fun_prop

theorem primitive44_cont (D : Sq) (A : Quad) (j k y z : Fin 4) (l : S) :
    Continuous (primitive44 U D A j k y z l) :=
  continuous_iff_continuousAt.mpr fun t => (primitive44_deriv hν he hs D A j k y z l t).continuousAt

end
end SlabHeat3D.EulerSum
