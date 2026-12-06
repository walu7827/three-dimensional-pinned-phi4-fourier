import SlabHeat3D.CausalIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Time L² Minkowski on the causal triangle, proved by testing against
the output length itself and applying Cauchy–Schwarz after Fubini. -/
theorem causal_minkowski {T A : ℝ} {x a b : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (cx : Continuous x) (ca : Continuous a) (cb : Continuous b)
    (ck : Continuous (Function.uncurry k))
    (px : ∀ t,0≤x t) (pa : ∀ t,0≤a t) (pb : ∀ t,0≤b t) (pk : ∀ t s,0≤k t s)
    (h : ∀ t ∈ Set.Icc 0 T,x t≤a t+∫ s in Set.Icc 0 t,k t s)
    (ha : Real.sqrt (∫ t in Set.Icc 0 T,a t^2)≤A)
    (hk : ∀ s ∈ Set.Icc 0 T,Real.sqrt (∫ t in Set.Icc s T,k t s^2)≤b s) :
    Real.sqrt (∫ t in Set.Icc 0 T,x t^2)≤A+∫ s in Set.Icc 0 T,b s := by
  let D := Real.sqrt (∫ t in Set.Icc 0 T,x t^2)
  have pd : 0≤D := Real.sqrt_nonneg _
  rcases pd.eq_or_lt with dz|dp
  · exact dz.ge.trans (add_nonneg ((Real.sqrt_nonneg _).trans ha) (integral_nonneg pb))
  have e := causal_integral_bound (T:=T) (cx.pow 2) (cx.mul ca) (continuous_const.mul cb)
    (k:=fun t s => x t*k t s) (by exact (cx.comp continuous_fst).mul ck)
    (fun t ht => by
      rw [sq,Pi.mul_apply,integral_const_mul,←mul_add]
      exact mul_le_mul_of_nonneg_left (h t ht) (px t))
    (fun s hs => by
      have c : Continuous (fun t => k t s) := ck.comp (continuous_id.prodMk continuous_const)
      apply (time_pair_bound cx c px (fun t => pk t s) s T).trans
      exact mul_le_mul (Real.sqrt_le_sqrt (time_mass_mono (cx.pow 2)
        (fun _ => sq_nonneg _) hs.1 le_rfl)) (hk s hs) (Real.sqrt_nonneg _) pd)
    (b:=fun s => D*b s)
  rw [integral_const_mul] at e
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add,←sq,show D^2=(∫ t in Set.Icc 0 T,x t^2) from
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact e.trans (add_le_add ((time_pair_bound cx ca px pa 0 T).trans
    (mul_le_mul_of_nonneg_left ha pd)) le_rfl)

end
end SlabHeat3D
