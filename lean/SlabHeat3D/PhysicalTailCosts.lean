import SlabHeat3D.RetainedLayers
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (B ξ : ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
variable {c C D H : ℝ}
local notation "m" => windowCount n
local notation "R" => growingWindows B n
local notation "T" => B*(n:ℝ)
local notation "A₀" => markIntegral T w
local notation "D₀" => timeSize T w
local notation "h₀" => Real.sqrt (T/((n:ℝ)+1))
local notation "r" => sourceRate c C

theorem last_cost_product (R' : ℕ → ℝ) (hc : 0≤c) (hp : 0≤C)
    (he' : 0≤ε) {d z : ℝ} (hd : 0≤d) (hz : 0≤z) (i : ℕ) :
    ε^i*lastCost c R' d z (i+1)≤
      layerFactor r (i+1+1)*d*qProduct ε R' (i+1)*z := by
  have f := (local_layer_constants hp c (i+1)).2.trans
    (layer_factor_mono (show 0≤r by unfold sourceRate; positivity) (Nat.le_succ (i+1)))
  have p := later_product_nonneg R' (i+1)
  rw [lastCost,q_product_identity]
  convert mul_le_mul_of_nonneg_right f
    (show 0≤d*(ε^i*laterProduct R' (i+1))*z by positivity) using 1 <;> ring

/-- The final *physical* term in (185), including the full source.
The coefficient lastRatio tends to zero for fixed c,C,H. -/
theorem physical_last_term (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (m+1)) (d : SourceDegreeBudget ν g ε C (m+1))
    (hc : 0≤c) (cp : 0≤C) (hp : 1≤H) (scale : ε*Real.sqrt n≤H) (hn' : 0<n) :
    ‖(ε:ℂ)^m*incomingRead hν hg he ξ hs R w K T (m+1)‖≤
      h₀*layerSize K*(D₀/Real.sqrt n)*lastRatio r H n := by
  have zp := layer_size_nonneg K
  have dp : 0≤D₀ := Real.sqrt_nonneg _
  have p := last_read_cost hν hg he hn' ξ hs R w K ht control a d
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left p (pow_nonneg he m)).trans
  rw [mul_left_comm (ε^m)]
  have y := (last_cost_product R hc cp he dp zp m).trans
    (mul_le_mul_of_nonneg_right (growing_last_term B r hn' he
      (zero_lt_one.trans_le hp) scale dp) zp)
  exact (mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg (T/((n:ℝ)+1)))).trans_eq (by ring)

include hn in
theorem physical_signed_layer (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D (m+1)) (d : SourceDegreeBudget ν g ε C (m+1))
    (cp : 0≤C) (hp : 1≤H) (scale : ε*Real.sqrt n≤H) {i : ℕ} (hi : i<m) :
    ‖signedLayer hν hg he hs ξ T R w K i‖≤
      h₀*layerSize K*(A₀+D₀/Real.sqrt n)*(3*growingMajorant r H i) := by
  have zp := layer_size_nonneg K
  have dp : 0≤D₀ := Real.sqrt_nonneg _
  have ap := mark_integral_nonneg T w
  obtain ⟨_,u,v⟩ := source_step_costs hν hg he hn ξ hs R w K ht control a d
    (Nat.succ_pos i) (Nat.succ_lt_succ hi)
  rw [signedLayer,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add u v))
    (pow_nonneg he i)).trans
  rw [←mul_add,mul_left_comm (ε^i)]
  have y := (macro_step_cost R cp he ap dp zp i).trans
    (mul_le_mul_of_nonneg_right (growing_step_bound B r hn he hp scale ap dp i) zp)
  exact (mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg (T/((n:ℝ)+1)))).trans_eq (by ring)

end
end SlabHeat3D
