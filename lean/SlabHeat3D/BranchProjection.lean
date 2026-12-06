import SlabHeat3D.PolarModePhase
import SlabHeat3D.SymbolComparison
import SlabHeat3D.BranchSymmetries
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

variable {ι : Type*} [Fintype ι]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
include hg hm

theorem branch_transpose_near (T : ι → ScalarMode) :
    HSNear (fun n i j => slabQuantize (n:=n) (M:=m n) (branchPolynomial T) j i)
      (fun n => slabQuantize (n:=n) (M:=m n) (branchPolynomial T)) := by
  refine HSNear.trans ?_ (same_symbol_near g hg hm
    (transposeMode ∘ branchPolynomial T) (branchPolynomial T) (fun x _ => transpose_branch_symbol T x))
  refine hs_near_sum univ (fun l n i j => modeMatrix (n:=n) (M:=m n) (branchPolynomial T l) j i)
    (fun l n => modeMatrix (n:=n) (M:=m n) (transposeMode (branchPolynomial T l))) ?_
  rintro ⟨s,l,i,j⟩
  simp only [branchPolynomial,polar_mode_transpose]
  exact phase_mode_near g hg hm _ (row_phase_limit _ _)

theorem branch_mirror_near (T : ι → ScalarMode) (ha : MirrorOddSymbol (scalarPolynomial T)) :
    HSNear (fun n i j => -slabQuantize (n:=n) (M:=m n) (branchPolynomial T)
      (packetMirror i) (packetMirror j))
      (fun n => slabQuantize (n:=n) (M:=m n) (branchPolynomial T)) := by
  refine HSNear.trans ?_ (same_symbol_near g hg hm
    (oddMirrorMode ∘ branchPolynomial T) (branchPolynomial T) (mirror_branch_symbol T ha))
  simp only [slabQuantize,←sum_neg_distrib]
  refine hs_near_sum univ
    (fun l n i j => -modeMatrix (n:=n) (M:=m n) (branchPolynomial T l) (packetMirror i) (packetMirror j))
    (fun l n => modeMatrix (n:=n) (M:=m n) (oddMirrorMode (branchPolynomial T l))) ?_
  rintro ⟨s,l,i,j⟩
  simp only [branchPolynomial,polar_mode_mirror]
  exact phase_mode_near g hg hm _ (row_phase_limit _ _)

/-- R12 §5 for the Hessian of the actual Wick test, after both projections.
The scalar input has already been made odd, as in the paper. -/
theorem projected_polynomial_limit (T : ι → ScalarMode) (ha : MirrorOddSymbol (scalarPolynomial T)) :
    Tendsto (fun n => normalizedHSSq (fun i j =>
      packetHessian (M:=m n) (wrappedWindow g n) (scalarPolynomial T) i j-
      slabQuantize (branchPolynomial T) i j)) atTop (𝓝 0) := by
  let A := fun n => packetMatrix (wrappedWindow g n) (packetSample (M:=m n) (scalarPolynomial T))
  let B := fun n => slabQuantize (n:=n) (M:=m n) (branchPolynomial T)
  have h : HSNear A B := (unprojected_polynomial_limit g hg hm T).2.2
  have e : (fun n i j => (B n i j+B n i j)/2)=B := by
    funext n i j
    ring
  have u := h.mid (h.transpose.trans (branch_transpose_near g hg hm T))
  rw [e] at u
  have v := u.mid (u.reflect.trans (branch_mirror_near g hg hm T ha))
  rw [e] at v
  exact v

end
end SlabHeat3D
