import SlabHeat3D.Birth215Tensor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "C₀" => (energyDriftMatrix W)ᵀ
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
variable {k : ℕ}
local notation "T" => ComplexSlots J (k+1)
local notation "E" => Real.exp

/-- Keep the full remaining label after taking the momentum slot. -/
def tailSignal215 (D : G) (w : ℝ → ℝ) (x : ℝ → T)
    (v : Fin k → J) (i : I) (t : ℝ) :=
  (w t:ℂ)*tensor214 (NormedSpace.exp (t • D)) (complexMomentumSlice (x t) i) v

theorem tail_mem215 (D : G) {w : ℝ → ℝ} (cw : Continuous w)
    {x : ℝ → T} (cx : Continuous x) (v : Fin k → J) (i : I) :
    MemLp (tailSignal215 D w x v i) 2 μ := by
  have c : Continuous (fun t => complexMomentumSlice (x t) i) :=
    continuous_pi fun u => (continuous_apply (slotCons (Sum.inr i : J) u)).comp cx
  have g : Continuous (tailSignal215 D w x v i) :=
    (Complex.continuous_ofReal.comp cw).mul ((continuous_apply v).comp (tensor_cont215 D c))
  exact (memLp_two_iff_integrable_sq_norm g.aestronglyMeasurable).mpr
    ((g.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

theorem tail_mass215 (D : G) (w : ℝ → ℝ) (x : ℝ → T)
    (t : ℝ) {H : ℝ} (op : ‖NormedSpace.exp (t • D)‖≤H) :
    (∑ v,cMass (fun i => tailSignal215 D w x v i t))≤
      (w t)^2*((H^k)^2*cMass (x t)) := by
  simp only [cMass,tailSignal215,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,←mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slice_mass_le (x t)) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    array_bound_complex (tensor_array_bound _ (array192 op) k) (complexMomentumSlice (x t) i)

theorem tail_energy215 {B D : ℝ} (scale : ε^2*R≤B)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    (size : ∀ t ∈ Icc (0:ℝ) R,cLength (x t)≤D) :
    signalMass215 R (tailSignal215 A w x)≤
      (∫ t,w t^2 ∂μ)*(((E (B*‖F‖))^k)^2*D^2) := by
  rw [signalMass215,←integral_mul_const]
  apply integral_mono_ae (integrable_finset_sum _ fun v _ =>
    signal_energy_integrable (tail_mem215 A cw cx) v)
    (((cw.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have op := flow_op215 (n:=n) (M:=M) p a s P Q ht.1
    ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans scale)
  refine (tail_mass215 A w x t op).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _))
  rw [←c_length_sq]
  exact pow_le_pow_left₀ (coeff_nonneg _) (size t ht) 2

end
end SlabHeat3D.EulerSum
