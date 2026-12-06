import SlabHeat3D.Marks215Fresh
import SlabHeat3D.Marks215Old
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
local notation "T" => ComplexSlots J (k+1)

open private average215 from SlabHeat3D.Birth215Rise

/-- The two alternatives below (216) for the true symmetrized rise.
Keep the delayed bound H inside the square integral for (217). -/
theorem rise_marks215 {h B C Z D : ℝ} (hr : 0<R) (hp : 0≤h) (hc : 0<C)
    (bp : 0≤B) (zp : 0≤Z) (scale : ε^2*R≤B)
    (decay : ∀ t ∈ Icc (0:ℝ) (R+h),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    (size : ∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤D)
    {H : ℝ → ℝ} (pos : ∀ t ∈ Icc (0:ℝ) R,0≤H t)
    (hi : Integrable (fun t => (w t*H t)^2) μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,∀ {j : ℕ} (e : MarkLayout (k+1) j) τ b,
      size193 τ W (t+h) e b (x t)≤H t)
    (e : MarkLayout (k+3) d) (σ : Sh) (c : C₂) :
    size193 σ W h e c (∫ t,w t • tensor214 (U t) (complexRaise W⁻¹ (x t)) ∂μ)≤
      ((k:ℝ)+1)*max
        ((∫ t,|w t| *markDecay (t+h) ∂μ)*(Real.exp (B*‖F‖)^(k+1)*Z*freshCost ν 1 C*D))
        (Real.exp (B*‖F‖)^(k+1)*Z*threeCost ν C*Real.sqrt (∫ t,(w t*H t)^2 ∂μ)) := by
  have card := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have ed : d=k+1 := by omega
  subst d
  have cy : Continuous (fun t => symSlots (x t)) := symMap215.continuous.comp cx
  dsimp only
  rw [average215 W⁻¹ A cw cx,size193_smul,rise_multiplicity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sym_read215; intro f
  by_cases hit : touchesNew f
  · exact le_max_of_le_left (fresh_time215 p a s P Q hp hc zp scale decay
      (fun t ht => (outer t ht).1) f hit cw cy
      (fun t ht => (sym_layer_size _).trans (size t ht)) σ c)
  obtain ⟨u,eq⟩ := match_old_layout f hit
  have n₀ := Fintype.card_congr u
  simp only [Fintype.card_sum,Fintype.card_fin] at n₀
  apply le_max_of_le_right
  rw [size193,same_marks_length193 σ W h _ _ _ eq]
  have old := old_time215 p a s P Q hr hc.le bp zp scale
    (fun t ht => decay t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => (outer t ht).2) σ c u cw cy pos hi
    (fun t ht τ b => sym_read215 W _ τ b _ _ (fun v => q t ht v τ b))
  refine old.trans_eq ?_
  rw [show k-2+3=k+1 by omega]

end
end SlabHeat3D.EulerSum
