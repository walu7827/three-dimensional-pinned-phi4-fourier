import SlabHeat3D.SlabEvolution
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {y f : ℝ → SlabCoord (Site n M) → ℂ}

/-- Differentiate the propagated state at the source time. The two
drift terms cancel by transposition of the actual coefficient kernel. -/
theorem propagated_source_deriv
    (dy : ∀ t i,HasDerivAt (fun a => y a i)
      ((complexStiffness (energyDriftMatrix U) *ᵥ y t) i+f t i) t)
    (t s : ℝ) (i : E) :
    HasDerivAt (fun r => slabEvolution U (t-r) (y r) i)
      (slabEvolution U (t-s) (f s) i) s := by
  have d : HasDerivAt (fun r => t-r) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub t
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    (dy s a).mul (((coefficient_entry_deriv U (t-s) a i).comp s d).ofReal_comp))
  apply h.congr_deriv
  simp only [slabEvolution,complexStiffness,Matrix.mulVec,dotProduct,Matrix.map_apply,
    Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_neg,
    Function.comp_apply,mul_neg,mul_one,add_mul,sum_mul,mul_sum,sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [sum_comm (f:=fun a b => (energyDriftMatrix U a b:ℂ)*y s b*
    (coefficientEntry U (t-s) a i:ℂ))]
  simp only [mul_assoc,mul_left_comm (y s _)]
  ring

theorem slab_duhamel (cf : Continuous f)
    (dy : ∀ t i,HasDerivAt (fun a => y a i)
      ((complexStiffness (energyDriftMatrix U) *ᵥ y t) i+f t i) t)
    {t : ℝ} (ht : 0≤t) (i : E) :
    y t i-slabEvolution U t (y 0) i=
      ∫ s in Set.Icc 0 t,slabEvolution U (t-s) (f s) i := by
  have c := slab_evolution_cont U (continuous_const.sub continuous_id) cf i (t:=fun s => t-s)
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _ => propagated_source_deriv U dy t s i) (c.intervalIntegrable _ _)
  rw [sub_self,slab_evolution_zero,sub_zero,intervalIntegral.integral_of_le ht,
    ←integral_Icc_eq_integral_Ioc] at q
  exact q.symm

end
end SlabHeat3D
