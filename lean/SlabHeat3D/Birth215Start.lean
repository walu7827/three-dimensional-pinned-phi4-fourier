import SlabHeat3D.Birth215Step
import SlabHeat3D.LengthIntegral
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
local notation "C₀" => (energyDriftMatrix W)ᵀ
local notation "V" => slabVolume n M
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z" => state214 W ε P Q K H g
local notation "E" => Real.exp
local notation "N" => (n:ℝ)

private theorem average_size215 {j : ℕ} {x : ℝ → ComplexSlots J j} (c : Continuous x)
    {D R : ℝ} (rp : 0≤R) (b : ∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤D) :
    layerSize (∫ t in Icc (0:ℝ) R,x t)≤R*D := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have h : Integrable x (volume.restrict (Icc (0:ℝ) R)) :=
    c.continuousOn.integrableOn_compact isCompact_Icc
  apply (div_le_iff₀ vp).mpr
  rw [←as_euclidean_norm,←asEuclidean.integral_comp_comm h]
  refine (norm_integral_le_integral_norm _).trans ?_
  have eq : (∫ _ in Icc (0:ℝ) R,D*Real.sqrt V)=R*D*Real.sqrt V := by
    rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left rp,smul_eq_mul,mul_assoc]
  rw [←eq]
  apply integral_mono_ae (asEuclidean.integrable_comp h).norm (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [as_euclidean_norm]
  exact (div_le_iff₀ vp).mp (b t ht)

private theorem propagated_size215 {j : ℕ} (D : G) (x : ComplexSlots J j)
    {L : ℝ} (lp : 0≤L) (h : ‖D‖≤L) :
    layerSize (tensor214 D x)≤L^j*layerSize x := by
  rw [layerSize,layerSize,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (coeff_of_square (pow_nonneg lp _)
    (array_bound_complex (tensor_array_bound _ (array192 h) j) x)) (Real.sqrt_nonneg _)

/-- The n⁻¹ prefactor in the input integral cancels its microscopic duration. -/
theorem start_bound215 (hn : 0<n) {B b L D G₀ : ℝ} (scale : N*ε^2≤b) (op : ‖F‖≤L)
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤G₀)
    (size : layerSize H≤D) {r : ℝ} (hr : r ∈ Icc (0:ℝ) B) :
    layerSize (Z 0 r)≤B*((E (b*B*L))^(2*l+4)*(G₀*D)) := by
  have np : 0<N := by positivity
  have bp := (mul_nonneg np.le (sq_nonneg ε)).trans scale
  have hp := hr.1.trans hr.2
  have dp := (layer_size_nonneg _).trans size
  have gp := (norm_nonneg _).trans (bound r hr)
  have rp := mul_nonneg np.le hr.1
  rw [micro_input214 W ε P Q K H g hn,intervalIntegral.integral_of_le rp,
    ←integral_Icc_eq_integral_Ioc,←Complex.coe_smul,smul_layer_size,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np),inv_mul_le_iff₀ np]
  let x := fun t : ℝ => g (r-t/n) • H
  have cx : Continuous x := (cg.comp (by fun_prop : Continuous (fun t : ℝ => r-t/n))).smul continuous_const
  have q (t : ℝ) (ht : t ∈ Icc (0:ℝ) (N*r)) :
      layerSize (tensor214 (U t) (x t))≤(E (b*B*L))^(2*l+4)*(G₀*D) := by
    have op' := (flow_op215 (n:=n) (M:=M) p a s P Q ht.1
      ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans (window215 scale hr))).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op (mul_nonneg bp hp)))
    refine (propagated_size215 _ _ (Real.exp_pos _).le op').trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show x t=g (r-t/n) • H from rfl,smul_layer_size]
    exact mul_le_mul (bound _ (back215 hn hr ht)) size (layer_size_nonneg _) gp
  refine (average_size215 (tensor_cont215 A cx) rp q).trans ?_
  rw [←mul_assoc N B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 np.le) (by positivity)

end
end SlabHeat3D.EulerSum
