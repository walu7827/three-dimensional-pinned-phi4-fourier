import SlabHeat3D.CumulantInsertion

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

/-- Ordinary differentiation of the finite moment polynomial, also at a
one-sided endpoint of the interpolation interval. -/
theorem cumulant_deriv_within (M : ℝ → Finset α → ℝ) (V : Finset α → ℝ)
    {u : Set ℝ} {h : ℝ} (hv : V ∅=0)
    (d : ∀ b ⊆ s,HasDerivWithinAt (fun t => M t b) (V b) u h) :
    HasDerivWithinAt (fun t => partitionCumulant (M t) s)
      ((V ⋆ₛ reciprocalMoment (M h)) s) u h := by
  rw [←partition_first_variation _ _ hv]
  unfold partitionCumulant
  apply HasDerivWithinAt.fun_sum
  intro p _
  apply HasDerivWithinAt.const_mul
  have a := HasDerivWithinAt.fun_finset_prod (u:=p.parts) (f:=fun b t => M t b) (f':=V)
    (fun b hb => d b (p.subset hb))
  simpa only [smul_eq_mul,mul_comm (V _)] using a

/-- R7 (58). Each insertion is a fresh label even if its physical site
already occurs. Only first derivatives of subset moments are required. -/
theorem cumulant_insertion_deriv {ι : Type*} [Fintype ι] (M : ℝ → Finset α → ℝ)
    (z : ι → α) (ε : ℝ) {u : Set ℝ} {h : ℝ}
    (hs : s.Nonempty) (hz : ∀ j,z j ∉ s) (h0 : M h ∅=1)
    (d : ∀ b ⊆ s,HasDerivWithinAt (fun t => M t b)
      (-ε*∑ j,(M h (insert (z j) b)-M h {z j}*M h b)) u h) :
    HasDerivWithinAt (fun t => partitionCumulant (M t) s)
      (-ε*∑ j,partitionCumulant (M h) (insert (z j) s)) u h := by
  let F := fun j b => M h (insert (z j) b)-M h {z j}*M h b
  let V := fun b => -ε*∑ j,F j b
  have hv : V ∅=0 := by simp [V,F,h0]
  apply (cumulant_deriv_within M V hv d).congr_deriv
  have e (j) := centered_insertion (M h) h0 hs (hz j)
  simp_rw [←e]
  unfold subsetProduct
  dsimp only [V,F]
  simp only [mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end
end SlabHeat3D
