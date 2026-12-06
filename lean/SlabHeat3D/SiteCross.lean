import SlabHeat3D.PortKernel
import SlabHeat3D.CrossRows
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {ι : Type*} [Fintype ι]

/-- Round 3 (20), with site order i, i', j, j'. -/
def siteCross (A B X Y : ι → ι → ℝ) (G H : ι → ι → ℂ) :=
  ∑ i, ∑ k, ∑ j, ∑ l, G i k*H j l*(A j i : ℂ)*(B l k : ℂ)*(X i l : ℂ)*(Y j k : ℂ)

def leftTest (A Y : ι → ι → ℝ) (i k j : ι) := (crossLeft A Y i k j : ℂ)
def rightTest (B X : ι → ι → ℝ) (i k j : ι) := (crossRight B X i k j : ℂ)

theorem site_cross_pair (A B X Y : ι → ι → ℝ) (G H : ι → ι → ℂ) :
    siteCross A B X Y G H=
      ∑ i, ∑ k, G i k*cPair H (leftTest A Y i k) (rightTest B X i k) := by
  simp only [siteCross,cPair,Finset.mul_sum,leftTest,rightTest,crossLeft,crossRight,Complex.ofReal_mul]
  iterate 4 apply sum_congr rfl; intro _ _
  ring

theorem site_cross_bound (A B X Y : ι → ι → ℝ) {G H : ι → ι → ℂ} {C D : ℝ}
    (c : 0≤C) (g : PairBound G C) (h : PairBound H D) :
    ‖siteCross A B X Y G H‖≤C*D*(∑ i, ∑ k, crossCost A B X Y i k) := by
  rw [site_cross_pair]
  simp only [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  apply (mul_le_mul (g.entry i k) (h.real (crossLeft A Y i k) (crossRight B X i k))
    (norm_nonneg _) c).trans_eq
  unfold crossCost
  ring

end
end SlabHeat3D
