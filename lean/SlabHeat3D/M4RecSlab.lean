import SlabHeat3D.M4Recursion
import SlabHeat3D.M4GrP
import SlabHeat3D.M4RiseSplit

/-!
# M4: the finite recursion on the slab (technical.tex)

technical.tex:
> `(∂_r-n𝖢_{j_i}+s_i)Z_{i,l}=𝟏_{i=l=0}nεχ𝖱_2O_2^{-1}F+𝟏_{i>0}nε𝖱_{j_{i-1}}Z_{i-1,l}+b_0𝒫_{j_i}Z_{i,l-1}`,
> `j_i=4+2i`, `𝖢_j=∑_{i≤j}(C^T)_i`, zero initial data, `𝒫_j` from (gr-P).

`recSlab` is `recZ` with level space `Ten J (2i+4)`, `A_i=n𝖢_{j_i}-s_i`, the rise
`nε𝖱` (`riseL`, the real slot rise `slotRaise` of le:graded on tensors), the
insertion `b_0𝒫_{j_i}` (`grP`), and source `χ(r)S_0` with `S_0=nε𝖱_2O_2^{-1}F`
given as a degree-four tensor. `rec_slab_first`, `rec_slab_next`: the recursion.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- **The rise `𝖱` on real tensors** (`slotRaise`, degree `d+1 → d+3`). -/
def riseL (A : Matrix I I ℝ) (d : ℕ) : Ten J (d+1) →L[ℝ] Ten J (d+3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (slotRaise A (WithLp.ofLp a))
      map_add' := fun a b => by
        ext t
        simp only [slotRaise,slotSym,slotInsert,slotCubic,WithLp.ofLp_add,PiLp.add_apply,Pi.add_apply,
          mul_add,sum_add_distrib,add_div]
      map_smul' := fun c a => by
        ext t
        simp only [slotRaise,slotSym,slotInsert,slotCubic,WithLp.ofLp_smul,PiLp.smul_apply,Pi.smul_apply,
          smul_eq_mul,RingHom.id_apply,mul_sum,sum_div]
        refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => sum_congr rfl fun q _ => ?_
        ring }

end

section slab
open Matrix
variable {n M : ℕ} [NeZero M]

/-- **The test tensors `Z_{i,l}(r)`** of technical.tex, `Z_{i,l}(r)∈Ten J (2i+4)`. -/
noncomputable def recSlab (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (s : ℕ → ℝ) {ι : Type*} [Fintype ι]
    (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (S0 : Ten (SlabCoord (Site n M)) 4) :
    (i : ℕ) → ℕ → ℝ → Ten (SlabCoord (Site n M)) (2*i+4) :=
  recZ (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4))
    (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-s i • 1) (fun i => grP U H a τ z (2*i+4))
    (fun i => ((n:ℝ)*ε) • riseL Ainv (2*i+3)) b0 (fun r => χ r • S0)

variable (U Ainv : Matrix (Site n M) (Site n M) ℝ) (ε b0 H : ℝ) (s : ℕ → ℝ) {ι : Type*} [Fintype ι]
    (a τ : ι → ℝ) (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (S0 : Ten (SlabCoord (Site n M)) 4)

theorem rec_slab_zero (i l : ℕ) : recSlab U Ainv ε b0 H s a τ z χ S0 i l 0=0 := by
  unfold recSlab; exact recZ_zero _ _ _ _ i l

theorem rec_slab_cont (hχ : Continuous χ) (i l : ℕ) : Continuous (recSlab U Ainv ε b0 H s a τ z χ S0 i l) := by
  unfold recSlab; exact recZ_cont (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4)) (src:=fun r => χ r • S0) _ _ _ _ (hχ.smul (continuous_const (y:=S0))) i l

/-- **The recursion, first level**: `(∂_r-n𝖢_4+s_0)Z_{0,0}=χS_0`,
`(∂_r-n𝖢_4+s_0)Z_{0,l+1}=b_0𝒫_4Z_{0,l}`. -/
theorem rec_slab_first (hχ : Continuous χ) (r : ℝ) :
    let Z := recSlab U Ainv ε b0 H s a τ z χ S0
    HasDerivAt (Z 0 0) ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (Z 0 0 r)-s 0 • Z 0 0 r+χ r • S0) r ∧
    ∀ l,HasDerivAt (Z 0 (l+1))
      ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (Z 0 (l+1) r)-s 0 • Z 0 (l+1) r+b0 • grP U H a τ z 4 (Z 0 l r)) r := by
  have := recZ_first (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4))
    (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-s i • 1) (fun i => grP U H a τ z (2*i+4))
    (fun i => ((n:ℝ)*ε) • riseL Ainv (2*i+3)) b0 (src:=fun r => χ r • S0) (hχ.smul (continuous_const (y:=S0))) r
  simpa using this

/-- **The recursion, higher levels**: `(∂_r-n𝖢_{j}+s_{i+1})Z_{i+1,0}=nε𝖱Z_{i,0}`,
`(∂_r-n𝖢_j+s_{i+1})Z_{i+1,l+1}=nε𝖱Z_{i,l+1}+b_0𝒫_jZ_{i+1,l}`, `j=2i+6`. -/
theorem rec_slab_next (hχ : Continuous χ) (i : ℕ) (r : ℝ) :
    let Z := recSlab U Ainv ε b0 H s a τ z χ S0
    HasDerivAt (Z (i+1) 0) ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (Z (i+1) 0 r)-s (i+1) • Z (i+1) 0 r+
      ((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i 0 r)) r ∧
    ∀ l,HasDerivAt (Z (i+1) (l+1))
      ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (Z (i+1) (l+1) r)-s (i+1) • Z (i+1) (l+1) r+
        ((n:ℝ)*ε) • riseL Ainv (2*i+3) (Z i (l+1) r)+b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l r)) r := by
  have := recZ_next (E:=fun i => Ten (SlabCoord (Site n M)) (2*i+4))
    (fun i => (n:ℝ) • cSum (energyDriftMatrix U)ᵀ-s i • 1) (fun i => grP U H a τ z (2*i+4))
    (fun i => ((n:ℝ)*ε) • riseL Ainv (2*i+3)) b0 (src:=fun r => χ r • S0) (hχ.smul (continuous_const (y:=S0))) i r
  simpa using this

end slab

end SlabHeat3D
