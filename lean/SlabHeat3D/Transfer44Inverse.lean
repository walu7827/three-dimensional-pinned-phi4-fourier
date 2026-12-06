import SlabHeat3D.Transfer44Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- R14 (125), approximate the true inverse chart using the periodic
product at time zero. The operator bound is fixed before the tolerance. -/
theorem transfer44_inverse :
    translates44 (fun n => complexChart (W n)⁻¹) (inverseBound44 ν+2) := by
  have k := inverseBound44_nonneg ν
  refine ⟨by positivity,fun d hd => ?_⟩
  let t := min 1 (d/8)
  have h : 0<t := by unfold t; positivity
  have c (i j) : Continuous (fun x => inverseSymbol44 ν x i j) :=
    continuous_finset_sum _ fun b _ => (line_symbol_cont p 0 i b).mul (bare_symbol_cont ν b j)
  obtain ⟨P,b⟩ := spatial_density _ c (fun _ => rfl) h
  refine ⟨_,inferInstance,P.terms,?_⟩
  have z := (((((flight_coupling_limits a scale).1.add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt).const_mul
      (shortCovarianceCost ν*(1+0))).const_mul (forwardCost ν 1))).add
        ((physical_chart_limit p a s scale m).const_mul (shortPropagationBound ν))
  simp only [Real.sqrt_zero,add_zero,mul_zero] at z
  filter_upwards [z.eventually_lt_const (half_pos hd)] with n small
  have u := inverse44_compare (n:=n) (M:=m n) p (a n) (s n)
  have v := shift_grid_rows k (row_frame_pair u.second) h.le (min_le_left _ _) P
    (spatial_grid_error _ _ (inverse44_grid p) P h.le b)
  refine ⟨v.pos,fun x => (u.first x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num)) (coeff_nonneg _)),v.second,?_⟩
  have r := u.gap
  rw [add_zero (1:ℝ)] at r
  replace r := r.trans small.le
  have q := v.gap
  rw [short_square_gap] at r q ⊢
  refine (hs_distance_triangle _ (inverseComparison44 ν) P.matrix).trans
    ((add_le_add r q).trans ?_)
  have g : Real.sqrt 2≤2 := by norm_num [Real.sqrt_le_iff]
  have w : t≤d/8 := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr g) h.le]

end
end SlabHeat3D.EulerSum
