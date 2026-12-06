import SlabHeat3D.Triple213Energy
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

variable {k : ℕ}
local notation "E" => (I → ComplexSlots J k)
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)≤1/10)
variable {R C D : ℝ}
variable (y : Site n M → Site n M) (c : Bool)
local notation "Q" => marked213 (k:=k) U y c
local notation "T" => triangle213Map (k:=k) U R
local notation "A" => average213 (k:=k) U R
local notation "M₀" => √(26*(mixedCost44 ν C*(1/ν^2)^2))
variable {x d : ℝ → (Site n M → ComplexSlots (SlabCoord (Site n M)) k)}
local notation "read" => timeRead213 p a s

/-- On each physical board the average costs R^(-1/2) on both time
quantities. At fixed R the difference has precisely the drift form. -/
theorem marked_bound213 (hn : 0<n) (hb : 0<B) (small : budget)
    (dp : 0≤D) (h : tails213 B D x d) (hr : 0<R) (cp : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6))) :
    ‖read hn hb.le h.1 Q‖≤testCost213 B D k*(M₀/√R)+
      rate213 ν B (k+1) ((R*readingScale ν^3)^2*D) ε n := by
  let f := (T).comp Q
  let g := (A).comp Q
  let l := (harmonicOperator U (k+2)).comp f
  have eq : Q=g-l := by
    apply ContinuousLinearMap.ext
    intro z
    change Q z=(Q z+l z)-l z
    rw [add_sub_cancel_right]
  have u : ∀ z,layerSize (g z)≤M₀/√R*tailSize213 z := by
    intro z
    change layerSize (A (Q z))≤_
    rw [average_eq213 _ hr,div_mul_eq_mul_div]
    exact triple_mean196 p a s 0 y c z hr cp decay
  have v (z : E) : layerSize (f z)≤R*readingScale ν^3*tailSize213 z := by
    let w : symmetricTensors J (k+3) := ⟨Q z,sym_mem196 _⟩
    rw [mul_assoc]
    exact (window196 p a s 0 hr w).2.trans
      (mul_le_mul_of_nonneg_left (triple_size196 p a s y c z) hr.le)
  have t := map_time213 f h.1
  have r := bound213 p a s hn hb small t
    (tail_integral213 hb.le (segment_l2 hb.le h.1.cont) h.2.1
      (fun z => layer_size_nonneg (f z)) v)
    (tail_integral213 hb.le h.1.vel h.2.2 (fun z => layer_size_nonneg (f z)) v)
  simp_rw [←grade_eq213 p a s] at r
  rw [eq,map_sub]
  exact (norm_sub_le ..).trans
    (add_le_add (time_bound213 p a s hn hb.le small dp h g (div_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) u) r)

end
end SlabHeat3D.EulerSum
