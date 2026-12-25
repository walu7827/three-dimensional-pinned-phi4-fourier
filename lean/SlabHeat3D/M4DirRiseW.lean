import SlabHeat3D.M4DirFacePay
import SlabHeat3D.M4RiseSharp
import SlabHeat3D.M4RetAllS

/-!
# M4, pr:dir-energy: the weighted rise work of the summed tensors

directional.tex, le:dir-return, second line: `Re⟨\mathcal S_{j+2}Z_{i+1},I_{i+1}⟩=b_0\sum_h⟨S_{\ne h}[\mathcal J(a)]_h⟩_{Z_i}+\mathcal R_i`.
In the factorial norms (`facW`, as in `rise_sharp`) the weighted rise work of the summed tensors is
`b_0⟨\hat Z_i,G\hat Z_i⟩` up to `w_i‖\hat Z_i‖\sum_le_l`, where `e_l` bounds
`‖nε𝖣^↓\mathcal S_wZ_{i+1,l}+b_0GZ_{i,l}‖` (the weighted descent `desc_rec_all_S`, with `G=∫_0^TG_S`)
(`rise_weighted`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The weighted rise work of the summed rescaled tensors.** -/
theorem rise_weighted (Sw : Matrix J J ℝ) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ)
    (G : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4)) (e : ℕ → ℝ)
    (hE : ∀ l ∈ range (P+1),‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • G (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e l) :
    let A := fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1
    let Pc := fun i => grP U H a τ z (2*i+4)
    let Rs' := fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))
    let src' := fun r => facW 0 • (χ r • S0)
    inner ℝ (prodOp (fun _ => Sw) (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P (i+1) r))
        (Rs' i (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)) ≤
      b0*inner ℝ (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r)
        (G (sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r))+
      facW i*((∑ l ∈ range (P+1),e l)*‖sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs' b0 src' P i r‖) := by
  intro A Pc Rs' src'
  set Rs := fun i => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)
  set src := fun r => χ r • S0
  have hw : ∀ i,facW i ≠ 0 := fun i => (facW_pos i).ne'
  rw [sumZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P facW hw (i+1) r,
    sumZ_scale (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P facW hw i r]
  set y := sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P (i+1) r
  set x := sumZ (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 src P i r
  have hy : y=∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r := rfl
  have hx : x=∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r := rfl
  have hEs : ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sw) y)+b0 • G x‖ ≤ ∑ l ∈ range (P+1),e l := by
    rw [hy,hx,map_sum,map_sum,map_sum,smul_sum,smul_sum,← sum_add_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum hE)
  have h1 := rise_scaled_le U⁻¹ (2*i+3) x (prodOp (fun _ => Sw) y) ((n:ℝ)*ε) b0 G (facW_pos i) (facW_sq i)
    (by rw [show 2*i+3+3=2*(i+1)+4 by ring]; exact facW_sq (i+1)) hEs
  rw [map_smul]
  rw [norm_smul,Real.norm_of_nonneg (facW_pos i).le] at h1 ⊢
  exact h1.trans_eq (by ring)

end
end SlabHeat3D
