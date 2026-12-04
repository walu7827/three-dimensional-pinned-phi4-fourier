import SlabHeat3D.InterpolationDerivatives
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "W" => Set.Icc (0:ℝ) 1

variable {δ : Type*} [Fintype δ]

/-- Fix signs at the requested endpoint before applying the scalar
mean value bound. All entries of the derivative are then evaluated
at the same interpolation point. -/
theorem row_increment (f d : δ → ℝ → ℝ)
    (a : ∀ j,∀ t ∈ W,HasDerivWithinAt (f j) (d j t) W t)
    {R : ℝ} (bound : ∀ t ∈ W,(∑ j,|d j t|)≤R)
    {h : ℝ} (hh : h ∈ W) :
    (∑ j,|f j h-f j 0|)≤R*h := by
  let c := fun j => if 0≤f j h-f j 0 then (1:ℝ) else -1
  have e (j : δ) : c j*f j h-c j*f j 0=|f j h-f j 0| := by
    rw [←mul_sub]
    unfold c
    split
    · rename_i p; rw [one_mul,abs_of_nonneg p]
    · rename_i p; rw [neg_one_mul,abs_of_neg (lt_of_not_ge p)]
  have d0 (t : ℝ) (ht : t ∈ W) :
      HasDerivWithinAt (fun u => ∑ j,c j*f j u) (∑ j,c j*d j t) W t :=
    HasDerivWithinAt.fun_sum (fun j _ => (a j t ht).const_mul _)
  have b (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖∑ j,c j*d j t‖≤R := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (bound t ⟨ht.1,ht.2.le⟩))
    exact Finset.sum_le_sum (fun j _ => by unfold c; split <;> simp)
  have m := norm_image_sub_le_of_norm_deriv_le_segment' d0 b h hh
  rw [Real.norm_eq_abs,←Finset.sum_sub_distrib,sub_zero] at m
  simp_rw [e] at m
  exact (le_abs_self _).trans m

/-- R21 needs an order bound, so the second application of the
mean value inequality can use the uniform bound on the whole segment.
The estimate retains the coupling squared, also when it vanishes. -/
theorem row_taylor (f d e : δ → ℝ → ℝ) (a : ∀ j,TwiceAlong (f j) (d j) (e j))
    {R : ℝ} (hn : 0≤R) (bound : ∀ t ∈ W,(∑ j,|e j t|)≤R) :
    (∑ j,|f j 1-f j 0-d j 0|)≤R := by
  let g := fun j t => f j t-t*d j 0
  let k := fun j t => d j t-d j 0
  have dg (j : δ) (t : ℝ) (ht : t ∈ W) : HasDerivWithinAt (g j) (k j t) W t := by
    have b := ((hasDerivWithinAt_id t W).mul_const (d j 0))
    rw [one_mul] at b
    exact (a j t ht).1.sub b
  have bk (t : ℝ) (ht : t ∈ W) : (∑ j,|k j t|)≤R :=
    (row_increment d e (fun j u hu => (a j u hu).2) bound ht).trans
      (mul_le_of_le_one_right hn ht.2)
  simpa [g,sub_right_comm] using row_increment g k dg bk (show (1:ℝ) ∈ W by simp)

end
end SlabHeat3D
