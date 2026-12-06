import SlabHeat3D.DensityRescaling
import SlabHeat3D.DensityOnSets
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

/-- The two estimates before rescaling. Used also for the fixed finite
combinations of R21 §5. -/
structure TimeDensityBounds (B : ℝ) (n : ℕ) (C e : ℝ) (j : ℝ → ℂ) : Prop where
  cont : Continuous j
  short : (∫ t in Icc 0 (densityCut n),‖j t‖)≤e
  long : (∫ t in Icc (densityCut n) (B*n),‖j t‖^2)≤C^2/n

variable {B C e : ℝ} {n : ℕ} {j : ℝ → ℂ}

theorem time_bounds_rescale (hb : 0<B) (hn : 0<n) (le : densityCut n≤B*n)
    (cp : 0≤C) (h : TimeDensityBounds B n C e j) :
    let g := macroLong n j
    let m := volume.restrict (Icc (0:ℝ) B)
    (∫ t in Icc (densityCut n) (B*n),‖j t‖^2)≤C^2/n ∧
    MemLp g 2 m ∧ (∫ x,‖g x‖^2 ∂m)≤C^2 ∧
    Integrable (fun x => (n:ℂ)*j ((n:ℝ)*x)-g x) m ∧
    (∫ x,‖(n:ℂ)*j ((n:ℝ)*x)-g x‖ ∂m)≤e ∧
    ∀ E : Set ℝ,MeasurableSet E → E ⊆ Icc 0 (B*n) →
      (∫ t in E,‖j t‖)≤e+C*Real.sqrt (volume.real E/n) := by
  intro g m
  have c := h.cont
  have a : MemLp g 2 m := macro_long_mem c n
  have f : Continuous (fun x : ℝ => (n:ℂ)*j ((n:ℝ)*x)) := by fun_prop
  refine ⟨h.long,a,?_,((continuous_density_mem f).sub a).integrable (by norm_num),
    (macro_short_error hb.le hn le j).trans_le h.short,
    fun _ ms sub => density_on_sets c cp h.short h.long ms sub⟩
  apply (macro_long_square hb.le hn j).trans_le
  exact (mul_le_mul_of_nonneg_left h.long (Nat.cast_nonneg n)).trans_eq
    (mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0))

end
end SlabHeat3D
