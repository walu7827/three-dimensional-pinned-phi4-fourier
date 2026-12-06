import SlabHeat3D.Read192Replace
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

open Fin.CommRing

def box192 (R : ℕ) : Finset RelativeStep :=
  let a := Finset.Icc (-(R:ℤ)) (R:ℤ)
  a ×ˢ a ×ˢ a

def shift192 (n M : ℕ) [NeZero M] (u : RelativeStep) : Equiv.Perm (Site n M) :=
  Equiv.addRight (wrapStep n M u)

theorem cover192 {i j : S} {R : ℕ} (h : slabSteps i j≤R) :
    ∃ u ∈ box192 R,shift192 n M u i=j := by
  unfold slabSteps at h
  refine ⟨((j.1.val:ℤ)-i.1.val,(j.2.1-i.2.1).valMinAbs,(j.2.2-i.2.2).valMinAbs),?_,?_⟩
  · simp only [box192,mem_product,Finset.mem_Icc]
    omega
  · change i+wrapStep n M _=j
    apply Prod.ext
    · change i.1+(((j.1.val:ℤ)-i.1.val : ℤ) : Fin (n+1))=j.1
      simp
    · apply Prod.ext <;> simp [wrapStep,ZMod.coe_valMinAbs]

/-- A positive sum over actual neighbors is covered by finitely many
translations. Coincident images may repeat. This only enlarges the bound.
The original rows still vanish beyond the open-slab distance. -/
theorem box_sum192 (R : ℕ) (i : S) (g h : S → ℝ) (hp : ∀ j,0≤h j)
    (near : ∀ j,slabSteps i j≤R → g j≤h j)
    (far : ∀ j,R<slabSteps i j → g j=0) :
    (∑ j,g j)≤∑ u ∈ box192 R,h (shift192 n M u i) := by
  let T := (box192 R).image (fun u => shift192 n M u i)
  have z (j : S) (hj : j ∉ T) : g j=0 := by
    apply far
    by_contra! b
    obtain ⟨u,hu,e⟩ := cover192 b
    exact hj (mem_image.mpr ⟨u,hu,e⟩)
  rw [←sum_subset (subset_univ T) (fun j _ hj => z j hj)]
  refine (sum_le_sum (g:=h) (fun j _ => ?_)).trans (sum_image_le_of_nonneg (fun j _ => hp j))
  rcases le_or_gt (slabSteps i j) R with b | b
  · exact near j b
  · rw [far j b]; exact hp j

end
end SlabHeat3D.EulerSum
