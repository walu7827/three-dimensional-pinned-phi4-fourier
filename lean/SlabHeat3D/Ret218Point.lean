import SlabHeat3D.Ret218Input
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M l : ℕ} [NeZero M]
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "Z" => state214 U ε P Q K H g

open private apply_triple218 from SlabHeat3D.Triple218Board
variable {B : ℝ}

/-- The left side of (218) after moving the signed return to the left. -/
def secondError218 (B : ℝ) (i : ℕ) (r : ℝ) :=
  down218 U (2*(l+i)+3) (Z (i+1) r)+ε • slots203 (Z i r) (ret218 U B)

theorem second_deriv218 {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) (r : ℝ) :
    HasDerivAt (secondError218 U ε P Q K H w B i)
      (secondError218 U ε P Q K H (deriv w) B i r) r :=
  ((down218 U (2*(l+i)+3)).hasFDerivAt.comp_hasDerivAt r
    (state_deriv218 U ε P Q K H cw sw (i+1) r)).add
    (((grade214 (ret218 U B) (2*(l+i)+3)).hasFDerivAt.comp_hasDerivAt r
      (state_deriv218 U ε P Q K H cw sw i r)).const_smul ε)

theorem second_point218 {ν : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
    (hn : 0<n) (cg : Continuous g) (sw : tsupport g ⊆ Ioo 0 B)
    (i : ℕ) {r δ : ℝ} (hr : 0≤r) :
    let W := hartreeEnergyRoot n M p zero_le_one a s
    let y := piece218 W ε P Q K H g i r
    let x := state214 W ε P Q K H g i r
    (∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,size193 σ W 0 e c y≤δ) →
    layerSize (newIntegral218 W ε P Q K H g i r-slots203 x (baseReturn218 W B))≤δ →
    layerSize (secondError218 W ε P Q K H g B i r)≤
      ε*((tripleCost218 ν (2*(l+i)+3)+6)*δ) := by
  intro W y x old close
  have q := apply_triple218 p a s P Q K H hn i hr cg old
  let v := newIntegral218 W ε P Q K H g i r-slots203 x (baseReturn218 W B)
  have eq : secondError218 W ε P Q K H g B i r=
      tripleError218 W ε P Q K H g i r-(6*ε) • v := by
    unfold secondError218 tripleError218 v x
    rw [new_integral218 W ε P Q K H g hn cg sw,ret218,map_smul,smul_sub,
      smul_smul ε (6:ℝ),mul_comm ε (6:ℝ)]
    abel
  rw [eq]
  refine (sub201 _ _).trans ((add_le_add q (show layerSize ((6*ε) • v)≤(6*ε)*δ from ?_)).trans_eq ?_)
  · rw [real_size219 _ (by positivity)]
    exact mul_le_mul_of_nonneg_left close (by positivity : 0≤6*ε)
  · ring

end
end SlabHeat3D.EulerSum
