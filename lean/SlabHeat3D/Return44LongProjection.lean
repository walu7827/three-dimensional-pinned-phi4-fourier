import SlabHeat3D.Return44LongIntegral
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
local notation "H" => referenceGibbs U
local notation "Vol" => slabVolume n M

local notation "Quad" => J → J → ℂ

theorem slots44_inverse (W : Root) (A : Quad) (t : ℝ) (a : Fin 4 → J) :
    slots44 W A t (complexChart W⁻¹) a=
      ∑ b,(tensorEntry (chartEntry W⁻¹) b a:ℂ)*slots44 W A t 1 b := by
  simp only [slots44,Pi.smul_apply,smul_eq_mul,sum_apply,WickDiagram.right_one]
  simp only [WickDiagram.right_tensor,tensorEntry,complexChart,Complex.ofReal_prod,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

/-- The same physical tensor controls the difference between the full
projection and the fixed interval already removed in (124). -/
theorem long44_projection (A : Quad) {L T : ℝ} (l : 0≤L) (h : L≤T) (ξ : ℝ) :
    integrated44 U A T ξ-integrated44 U A L ξ=
      fun a => ∑ b,(tensorEntry (chartEntry U⁻¹) b a:ℂ)*long44 U A L T ξ b := by
  funext a
  have c : Continuous (fun t => portPhase ξ t*slots44 U A t (complexChart U⁻¹) a) :=
    (phase_cont ξ).mul (slots44_cont hν he hs A (complexChart U⁻¹) a)
  have d := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 L (μ:=volume)) (c.intervalIntegrable L T (μ:=volume))
  rw [intervalIntegral.integral_of_le l,intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le (l.trans h)] at d
  simp only [Pi.sub_apply,integrated44]
  rw [←d,add_sub_cancel_left]
  simp_rw [slots44_inverse,mul_sum,mul_left_comm (portPhase ξ _) ((tensorEntry _ _ _:ℝ):ℂ)]
  rw [integral_finset_sum]
  · simp only [integral_const_mul,long44]
  · intro b _
    exact (continuous_const.mul ((phase_cont ξ).mul (slots44_cont hν he hs A 1 b))).integrableOn_Ioc

theorem long44_harmonic (A : Quad) {L T : ℝ} (l : 0≤L) (h : L≤T) (ξ : ℝ) {b : ℝ}
    (d : (Real.sqrt Vol)⁻¹*cLength (long44 U A L T ξ)≤b) :
    slabPower H (energyAppellTensor U H (integrated44 U A T ξ)-
      energyAppellTensor U H (integrated44 U A L ξ))≤
        (Nat.factorial 4:ℝ)*((1+1/ν)^4*b)^2 := by
  let X := integrated44 U A T ξ-integrated44 U A L ξ
  have e : energyAppellTensor U H (integrated44 U A T ξ)-
      energyAppellTensor U H (integrated44 U A L ξ)=energyAppellTensor U H X := by
    funext x
    simp only [X,Pi.sub_apply,energyAppellTensor,mul_sub,sum_sub_distrib]
  have p : 0≤(1+1/ν)^4 := by positivity
  have a : cLength X≤(1+1/ν)^4*cLength (long44 U A L T ξ) := by
    unfold X
    rw [long44_projection hν he hs A l h]
    exact transpose_coeff_bound p (tensor_array_bound _
      (inverse_chart_bound hν zero_le_one he hs) 4) _
  have g := (mul_le_mul_of_nonneg_left a (by positivity : 0≤(Real.sqrt Vol)⁻¹)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left d p :
      (Real.sqrt Vol)⁻¹*((1+1/ν)^4*cLength (long44 U A L T ξ))≤(1+1/ν)^4*b)
  have z := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤(Real.sqrt Vol)⁻¹) (coeff_nonneg X)) g 2
  rw [mul_pow,inv_pow,Real.sq_sqrt slab_volume_pos.le,c_length_sq,inv_mul_eq_div] at z
  rw [e]
  refine (ordered_wick_power hν he hs X).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)

end
end SlabHeat3D.EulerSum
