import SlabHeat3D.Parts152Labels
import SlabHeat3D.Parts152Center
import SlabHeat3D.PolarEndpointBound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

open private trial_power from SlabHeat3D.PolarEndpointBound

theorem hessian152_bound {X : Mat} {d : ℝ} (k : 0≤d) (h : PairBound X d) :
    PairBound (hessian152 U (odd152 X)) (((1+1/ν)*(d+d))*(1+1/ν)) := by
  have b : 0≤1+1/ν := by positivity
  have c : PairBound (complexChart U⁻¹) (1+1/ν) := by
    apply matrix_pair_of_action
    exact fun z => coeff_of_square b (array_bound_complex (inverse_chart_bound p zero_le_one a s) z)
  have r : PairBound (odd152 X) d := packet_odd_bound h
  have t : PairBound (odd152 X+(odd152 X)ᵀ) (d+d) := return_pair_add r (pair_transpose r)
  have e : PairBound (complexChart U⁻¹)ᵀ (1+1/ν) := pair_transpose c
  exact matrix_pair_mul (by positivity) b (matrix_pair_mul b (add_nonneg k k) e t) c

/-- The three estimates of (152) for the six same-site pairs. The
last norm uses the original interacting Gibbs law and volume. -/
theorem r17_152_bounds (hp : 0<ε) {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    let Q := odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ)
    let E := odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ)
    let b := 6*budget152 ν d ε L T
    PairBound Q (6*((T-L)*(cost152 ν d*ε))) ∧ size44 E≤Real.sqrt 2*b ∧
    Real.sqrt (testPower ν 1 ε (wick152 U E))≤polarSize ν (((1+1/ν)*(b+b))*(1+1/ν)) := by
  intro Q E b
  have x := cost152_nonneg ν d
  have r := sub_nonneg.mpr u
  have j : 0≤b := by unfold b budget152 remCost152; positivity
  have m := collect152_bound (fun v w y z => error152 U K Δ ε A v w y z L T ξ)
    (fun v w y z => (error152_bounds p a s hp k h l u v w y z ξ).1)
  have q := collect152_bound (fun v w y z => q152 U K Δ ε A v w y z L T ξ)
    (fun v w y z => (q152_bounds p a s hp k h l u v w y z ξ).1)
  refine ⟨packet_odd_bound q,short_pair_size j (packet_odd_bound m),?_⟩
  unfold E
  rw [center152]
  exact trial_power p a s (by positivity) (hessian152_bound p a s j m)

end
end SlabHeat3D.EulerSum
