import SlabHeat3D.Four148Decay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

local notation "Vol" => slabVolume n M

def attachFour148 (E : S → S → ℂ) (F Y : S → J → ℂ) : Mat :=
  Matrix.of fun c d => ∑ l,∑ i,F l c*Y i d*E l i

/-- Attach the two surviving energy rows after the diagonal or
entrywise contraction. The sole volume factor comes from the l sum. -/
theorem attachFour148_size {E : S → S → ℂ} {F Y : S → J → ℂ} {b k : ℝ}
    (p : 0≤k) (h : ReturnFrame F k) (g : ReturnFrame Y k)
    (d : 0≤b) (u : ∀ l,cLength (E l)≤b) :
    size44 (attachFour148 E F Y)≤k*(k*b) := by
  have v := Real.sqrt_pos.mpr (slab_volume_pos (n:=n) (M:=M))
  have e : rowHS E≤Real.sqrt Vol*b := by
    apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg v.le d)).mp
    rw [row_hs_sq,mul_pow,Real.sq_sqrt slab_volume_pos.le]
    calc
      _ ≤ ∑ _ : S,b^2 := sum_le_sum fun l _ => by
        have z := pow_le_pow_left₀ (coeff_nonneg _) (u l) 2
        rw [c_length_sq] at z
        exact z
      _ = _ := by simp [Site,slabVolume,area,pow_two]
  let Z := rowJoin E (fun j i => Y i j)
  have t : (attachFour148 E F Y : J → J → ℂ)=
      fun c d => rowJoin (fun j l => Z l j) (fun j l => F l j) d c := by
    funext c d
    simp only [attachFour148,Matrix.of_apply,Z,rowJoin,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold size44
  rw [t,row_hs_flip,inv_mul_le_iff₀ v]
  refine (row_join_hs _ p (return_frame_flip p h)).trans ?_
  rw [row_hs_flip]
  exact (mul_le_mul_of_nonneg_left ((row_join_hs E p (return_frame_flip p g)).trans
    (mul_le_mul_of_nonneg_left e p)) p).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
