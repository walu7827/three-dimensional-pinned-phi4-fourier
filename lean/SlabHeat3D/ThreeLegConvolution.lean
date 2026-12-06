import SlabHeat3D.LegFourierSquares
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "W" => SlabWave
local notation "pairLaw" => waveLaw.prod waveLaw

def legProduct (a : W) (f g r : W → ℂ) (z : W × W) :=
  f z.1*g z.2*r (a+z.1-z.2)

private theorem char_shift (h : RelativeStep) (a b c : W) :
    stepWave h (a+b-c)=stepWave h a*stepWave h b*conj (stepWave h c) := by
  have t (n : ℤ) (x y : WaveCircle) : fourier n (x+y)=fourier n x*fourier n y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  simp [stepWave,sub_eq_add_neg,t]
  ring

variable {f g r : W → ℂ} {B : ℝ}

private theorem finite_leg (a : W) (cf : Continuous f) (cg : Continuous g)
    (H : Finset RelativeStep) (e : ∀ k,r k=∑ h ∈ H,legCoeff r h*stepWave h k) :
    (∫ z,legProduct a f g r z ∂pairLaw)=
    ∑ h ∈ H,stepWave h a*(∫ k,f k*stepWave h k ∂waveLaw)*legCoeff g h*legCoeff r h := by
  let F := fun h k => f k*stepWave h k
  let G := fun h k => g k*conj (stepWave h k)
  have t (z : W × W) : legProduct a f g r z=
      ∑ h ∈ H,(stepWave h a*legCoeff r h)*(F h z.1*G h z.2) := by
    rw [legProduct,e,Finset.mul_sum]
    apply sum_congr rfl
    intro h _
    rw [char_shift]
    unfold F G
    ring
  simp_rw [t]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro h _
    rw [integral_const_mul,integral_prod_mul (F h) (G h)]
    unfold F G legCoeff
    ring
  · intro h _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (by unfold F G stepWave; fun_prop)

/-- R1 three kernels. The fourth wave uses a finite Fourier approximation,
with both square sums bounded before the uniform error goes to zero. -/
theorem three_leg_bound (a : W) (cf : Continuous f) (cg : Continuous g) (cr : Continuous r)
    (bf : ∀ k,‖f k‖≤1) (bg : ∀ k,‖g k‖≤1) (br : ∀ k,‖r k‖≤1)
    (p : 0≤B) (b : ∀ h,‖∫ k,f k*stepWave h k ∂waveLaw‖≤B) :
    ‖∫ z,legProduct a f g r z ∂pairLaw‖≤B := by
  have lim : Tendsto (fun d : ℝ => d+B*(1+d)) (𝓝[>] 0) (𝓝 B) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using t.add (tendsto_const_nhds (x:=B) |>.mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add t))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ (d : 0<δ)
  obtain ⟨R,c,err,H,e⟩ := leg_polynomial cr d
  have m (k) : ‖R k‖≤1+δ := by
    have t := norm_add_le (r k) (R k-r k)
    rw [add_sub_cancel, norm_sub_rev] at t
    exact t.trans (add_le_add (br k) (err k))
  have it {v : W → ℂ} (cv : Continuous v) : Integrable (legProduct a f g v) pairLaw := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold legProduct
    fun_prop
  rw [add_comm δ]
  refine (norm_le_insert' _ (∫ z,legProduct a f g R z ∂pairLaw)).trans (add_le_add ?_ ?_)
  swap
  · rw [←integral_sub (it cr) (it c)]
    have t (z : W × W) : ‖legProduct a f g r z-legProduct a f g R z‖≤δ := by
      rw [legProduct,legProduct,←mul_sub,norm_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (bf _) (norm_nonneg _)
        (bg _))).trans (err _)
    simpa using norm_integral_le_of_norm_le_const (μ := waveLaw.prod waveLaw) (Eventually.of_forall t)
  · rw [finite_leg a cf cg H e]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ B*∑ h ∈ H,‖legCoeff g h‖*‖legCoeff R h‖ := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro h _
        have u : ‖stepWave h a‖=1 := by simp [stepWave]
        simp only [norm_mul,u,one_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_right (b h) (by positivity)
      _ ≤ B*(1+δ) := by
        apply mul_le_mul_of_nonneg_left _ p
        refine (Real.sum_mul_le_sqrt_mul_sqrt H (fun h => ‖legCoeff g h‖)
          (fun h => ‖legCoeff R h‖)).trans ?_
        simpa using mul_le_mul (leg_square cg zero_le_one bg H)
          (leg_square c (by positivity) m H) (Real.sqrt_nonneg _) zero_le_one

end
end SlabHeat3D
