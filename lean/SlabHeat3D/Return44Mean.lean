import SlabHeat3D.Return44MixedGraph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
variable {R : ℝ}

/-- Sum the ordered estimate over the complete odd family. There is
no oddness assumption on an individual graph. -/
theorem local_power44 {ι : Type} [Fintype ι] (u : ι → Pattern44) {r : ℕ} {K C : ℝ}
    (b : PatternFamily44 u r K) (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6))) :
    slabPower H (harmonicMean U R (localSum44 u r U))≤
      (Fintype.card (Bool × ι):ℝ)^2*patternCost44 ν K C/R := by
  let X := fun j : Bool × ι => (u j.2).graph (n:=n) (M:=M) r j.1
  have g (j) : Function.HasTemperateGrowth (harmonicMean U R ((X j).test U)) := by
    rw [diagram_inverse_chart hν he hs,harmonic_tensor_mean hν he hs hR]
    exact energy_tensor_growth _ _ _
  rw [localSum44,mean_diagram_sum (n:=n) (M:=M) hν he hs (fun _ : Bool × ι => localShape44) X hR.le]
  apply (finite_mean_power hν he hs _ g).trans
  have a (j : Bool × ι) := pattern_power44 hν he hs hR hc decay (u j.2) r j.1
    (b.2 n M j.2 j.1).2
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => a j))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Bool × ι)))).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤e n)
    {ℓ B A : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
    (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)

include hν scale ha aspect

/-- R14 (121), the mixed harmonic square estimate required by (123).
The constant is chosen after the finite family and before both slab
sizes and the averaging time. -/
theorem r14_mean44 (hb : 0≤B) : Mean44 (m:=m) hν a B := by
  obtain ⟨E,C,ep,_,cp,h⟩ := slab_position_decay hν hb ha
  intro ι k u r K b
  let D := (Fintype.card (Bool × ι):ℝ)^2*patternCost44 ν K C
  refine ⟨max D 0,le_max_right _ _,?_⟩
  filter_upwards [aspect,(flight_coupling_limits a scale).1.eventually_lt_const ep] with n size small
  intro s R hr rt
  have rp := zero_lt_one.trans_le hr
  exact (local_power44 hν (a n) s u b rp cp (fun t ht =>
    h n (m n) size (e n) (a n) small.le s t ht.1 (ht.2.trans rt))).trans
    (div_le_div_of_nonneg_right (le_max_left D 0) rp.le)

end
end SlabHeat3D.EulerSum
