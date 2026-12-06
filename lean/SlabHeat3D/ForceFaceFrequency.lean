import SlabHeat3D.ForceDiagonalRead
import SlabHeat3D.ForceClockParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

/-- R8 following (68). At the origin the position pair vanishes.
At infinity both the primitive and its derivative are integrable. -/
theorem force_face_parts (ξ : ℝ) (i : I) :
    2*forcePair (faceHessian W ξ) (prow i) (qrow i)=
      ((ξ:ℂ)*Complex.I)*(∫ t in Ioi 0,portPhase ξ t*internalPrimitive W i t) := by
  have a := force_pair_integral (face_time_integrable hν unitSpring he hs) ξ (prow i) (qrow i)
  rw [integrated_face] at a
  rw [a.2]
  refine force_clock_infinite (fun t => (internal_derivative hν he hs i t).congr_deriv ?_)
    (internal_zero hν he hs i) (internal_primitive_mass hν he hs i).1 ξ a.1
  rw [internalSlope,contact_pair_hessian,forcePair,cPair]
  congr 1
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- Uniform in the site and slab, including exact cancellation at η=0. -/
theorem force_face_bound (η : ℝ) (i : I) :
    ‖forceDiagonal W (energyAppellTensor W ρ (halfSlots (faceHessian W (η/n)))) i‖≤
      (1/2*(1/ν)+1/(2*ν^2))*min 1 (|η|/n) := by
  rw [force_diagonal_read hν he hs (face_hessian_symmetric _ _)]
  refine force_min_bound (by positivity) (by positivity) (by positivity)
    (force_site_bounds hν he hs (by norm_num) (face_hessian_bound hν unitSpring he hs _) i).1 ?_
  have p := congrArg norm (force_face_parts hν he hs (η/n) i)
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),Complex.norm_ofNat] at p
  have q := (force_phase_mass (internalPrimitive W i) (Ioi 0) (η/n)).trans
    (internal_primitive_mass hν he hs i).2
  have b := mul_le_mul_of_nonneg_left q (by positivity : 0≤|η|/n)
  rw [mul_comm (1/(2*ν^2))]
  refine le_trans ?_ (p.le.trans b)
  linarith [norm_nonneg (forcePair (faceHessian W (η/n)) (prow i) (qrow i))]

end
end SlabHeat3D
