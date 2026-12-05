import SlabHeat3D.StripInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

private theorem distance_flip (A D : J → J → ℂ) : hsDistance A D=hsDistance D A := by
  unfold hsDistance normalizedHSSq cMass
  simp_rw [norm_sub_rev (A _ _)]

/-- First take the board limit with the translation test fixed. Then
send its error to zero. Both triangle inequalities concern the same P. -/
theorem bulk_distance_limit {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    (A P : BoardMatrices m) (H : ℕ → BoardMatrices m)
    {d e : ℕ → ℝ} {D : ℝ} (r : ℕ → ℕ → ℝ)
    (approx : ∀ j,Tendsto (fun n => hsDistance (H j n) (P n)) atTop (𝓝 (d j)))
    (error : ∀ j,Tendsto (r j) atTop (𝓝 (e j)))
    (bound : ∀ j,∀ᶠ n in atTop,hsDistance (A n) (H j n)≤r j n)
    (hd : Tendsto d atTop (𝓝 D)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => hsDistance (A n) (P n)) atTop (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := ((hd.sub he).eventually (lt_mem_nhds (by simpa using hx : x<D-0))).exists
    filter_upwards [((approx j).sub (error j)).eventually (lt_mem_nhds hj),bound j] with n t b
    have u := hs_distance_triangle (H j n) (A n) (P n)
    rw [distance_flip (H j n) (A n)] at u
    exact t.trans_le (sub_le_iff_le_add.mpr (u.trans (by linarith)))
  · intro x hx
    obtain ⟨j,hj⟩ := ((he.add hd).eventually (gt_mem_nhds (by simpa using hx : 0+D<x))).exists
    filter_upwards [((error j).add (approx j)).eventually (gt_mem_nhds hj),bound j] with n t b
    exact lt_of_le_of_lt ((hs_distance_triangle _ (H j n) _).trans (add_le_add b le_rfl)) t

variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))

/-- Quantitative input replacement in (111), with an actual convergent
majorant at each fixed order. This also controls the lower comparison. -/
theorem bulk_input_error (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {B : ℝ} (hb : 0≤B) (η : ℝ) (H : ScalarPolynomialData) :
    ∃ r : ℕ → ℝ,Tendsto r atTop (𝓝 (B*(Real.sqrt 2*‖symbolClass f-polynomialInput H‖))) ∧
      ∀ᶠ n in atTop,hsDistance (bulkHessian (U n) (packetHessian (wrappedWindow g n) f) B (η/n))
        (bulkHessian (U n) (oddTranslation H) B (η/n))≤r n := by
  have t := (((odd_polynomial_limit g hg hm H.terms).sqrt).const_add
    (Real.sqrt 2*‖symbolClass f-polynomialInput H‖)).const_mul B
  rw [Real.sqrt_zero,add_zero] at t
  refine ⟨_,t,?_⟩
  filter_upwards [wrapped_unit g hg,eventually_gt_atTop 0] with n u hn
  have b := Real.sqrt_le_sqrt (bulk_hs_difference hν unitSpring (he n) (hs n)
    (packetHessian (M:=m n) (wrappedWindow g n) f) (oddTranslation H) hn hb (η/n))
  rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hb] at b
  have a := packet_approximation_bound (M:=m n) u (symbolClass f) H
  rw [physical_packet_class u f hf] at a
  exact b.trans (mul_le_mul_of_nonneg_left a hb)

end
end SlabHeat3D
