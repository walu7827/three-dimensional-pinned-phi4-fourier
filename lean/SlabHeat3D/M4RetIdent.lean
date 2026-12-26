import SlabHeat3D.M4RetPlain
import SlabHeat3D.M4DescUnif
import SlabHeat3D.M4DirTensor

/-!
# M4: the plain return generator is the return matrix of le:gr-sum

`retG 1` (the return generator of the weight `S=1`) is `6∑_h(KU^*)_h=6(KU^*)_{[j]}` with
`KU^*=`returnMatrix203 (`retG_one_eq`). So `desc_slab_unif` at the weights `S_s=S_l=1` and the
cut `T` is the descent input `e_{i,l}` of `gr_sum_slab_coarse`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem retG_one_eq (U : Matrix I I ℝ) (i : ℕ) (t : ℝ) :
    retG 1 (energyDriftMatrix U)ᵀ U i t=
      ((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 U t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))) := by
  unfold retG
  rw [ret_kernel,kernel_true_eq,one_mul]
  congr 1
  unfold cSum
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [legOp_eq_prodOp]

theorem retG_one_int_eq (U : Matrix I I ℝ) (i : ℕ) (T : ℝ) :
    (∫ t in (0)..T,retG 1 (energyDriftMatrix U)ᵀ U i t)=
      ∫ t in (0)..T,((6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 U t) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))) :=
  intervalIntegral.integral_congr fun t _ => retG_one_eq U i t

end
end SlabHeat3D
