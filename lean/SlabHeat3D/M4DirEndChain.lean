import SlabHeat3D.M4DirEndP1

/-!
# M4, pr:dir-energy: the endpoint comparison on the tensor

directional.tex, proof of pr:dir-energy: "If `P` applies `S(0)` on any subset of the other legs, (P1)
on `P^{1/2}Z` gives `⟨PS_h(0)⟩_Z\ge(1+ξ_0/2)⟨P⟩_Z-η_*` […]. Similarly at `T_0`. Iterating `j` times
costs `C^jη_*`." A one-leg bound `q|y|^2-y^TEy\le y^TSy` (`end_weight_lower`) and a bound `η` on every
error reading `⟨\prod_{h\ne k}T_hE_k⟩_Z` along the chain give `N^S\ge q^j‖Z‖^2-jq^jη`
(`end_lower_ten`); the upper form `y^TSy\le q|y|^2+y^TEy` (`end_weight_upper`) gives
`N^S\le q^j‖Z‖^2+jη` (`end_upper_ten`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **The lower endpoint on the tensor.** -/
theorem end_lower_ten {j : ℕ} {S E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef)
    {q η : ℝ} (hq1 : 1 ≤ q) (hη : 0 ≤ η)
    (hq : ∀ y,q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y-bil E y y ≤ bil S y y)
    (Z : Ten (SlabCoord (Site n M)) j)
    (hE : ∀ k (hk : k < j),inner ℝ (prodOp (Function.update (chainW S k) ⟨k,hk⟩ E) Z) Z ≤ η) :
    q^j*‖Z‖^2-j*q^j*η ≤ inner ℝ (prodOp (fun _ => S) Z) Z :=
  chain_lower hq1 hη Z fun k hk => by
    have := chain_step hS hq k hk Z
    linarith [hE k hk]

/-- **The upper endpoint on the tensor.** -/
theorem end_upper_ten {j : ℕ} {S E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef)
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη : 0 ≤ η)
    (hq : ∀ y,bil S y y ≤ q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y+bil E y y)
    (Z : Ten (SlabCoord (Site n M)) j)
    (hE : ∀ k (hk : k < j),inner ℝ (prodOp (Function.update (chainW S k) ⟨k,hk⟩ E) Z) Z ≤ η) :
    inner ℝ (prodOp (fun _ => S) Z) Z ≤ q^j*‖Z‖^2+j*η :=
  chain_upper hq0 hq1 hη Z fun k hk => by
    have := chain_step_up hS hq k hk Z
    linarith [hE k hk]

end
end SlabHeat3D
