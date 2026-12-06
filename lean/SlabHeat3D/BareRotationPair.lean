import SlabHeat3D.BareRotation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))

theorem bare_rotation_pair (hν : 0<ν) (t : ℝ) (v w : J → ℝ) :
    (bareRotation ν t *ᵥ v) ⬝ᵥ (bareRotation ν t *ᵥ w)=v ⬝ᵥ w := by
  let a := fun s => bareRotation ν s *ᵥ v
  let b := fun s => bareRotation ν s *ᵥ w
  have d (s : ℝ) : HasDerivAt (fun r => a r ⬝ᵥ b r) 0 s := by
    have e : (bareSpin ν *ᵥ a s) ⬝ᵥ b s+a s ⬝ᵥ (bareSpin ν *ᵥ b s)=0 := by
      rw [dotProduct_mulVec (a s) (bareSpin ν),←mulVec_transpose,bare_spin_skew hν,neg_mulVec,neg_dotProduct,
        add_neg_cancel]
    rw [←e]
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      (hasDerivAt_pi.mp (bare_rotation_deriv hν v s) j).mul
        (hasDerivAt_pi.mp (bare_rotation_deriv hν w s) j))
    simpa only [dotProduct,Finset.sum_add_distrib,a,b] using h
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simpa only [a,b,bare_rotation_zero hν,one_mulVec] using e

theorem bare_rotation_orthogonal (hν : 0<ν) (t : ℝ) :
    (bareRotation ν t : Matrix J J ℝ)*(bareRotation ν t)ᵀ=1 := by
  apply mul_eq_one_comm.mp
  ext i j
  have e := bare_rotation_pair hν t (unitRow i) (unitRow j)
  rw [mulVec_single_one,mulVec_single_one,single_dotProduct,one_mul] at e
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using e

def bareLeg (ν t : ℝ) (v : J → ℝ) := (bareRotation ν t)ᵀ *ᵥ v

theorem bare_leg_pair (hν : 0<ν) (t : ℝ) (v w : J → ℝ) :
    bareLeg ν t v ⬝ᵥ bareLeg ν t w=v ⬝ᵥ w := by
  rw [bareLeg,bareLeg,dotProduct_mulVec,←mulVec_transpose,transpose_transpose,
    mulVec_mulVec,bare_rotation_orthogonal hν,one_mulVec]

theorem bare_leg_read (hν : 0<ν) (t : ℝ) (v : J → ℝ) (x : Ph) :
    chartRead U v (bareState ν t x)=chartRead U (bareLeg ν t v) x := by
  rw [chart_read_value,bare_rotation_chart hν,dotProduct_mulVec,chart_read_value,bareLeg,mulVec_transpose]

end
end SlabHeat3D
