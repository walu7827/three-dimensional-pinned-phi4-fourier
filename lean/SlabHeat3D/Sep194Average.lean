import SlabHeat3D.Sep194Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J k
local notation "V" => slabVolume n M
local notation "Sh" => Equiv.Perm I

theorem average194 (H : Mat) (K : X) (u v : Sh) (i j : Bool) {b : ℝ}
    (h : ∀ e : MarkLayout k d,cLength (read193 ![u,v] H 0 e ![i,j] K)≤b)
    (e : MarkLayout k d) :
    cLength (read193 ![u,v] H 0 e ![i,j] (symSlots K))≤b := by
  have r : read193 ![u,v] H 0 e ![i,j] (symSlots K)=
      (((k.factorial:ℝ)⁻¹:ℝ):ℂ) •
        ∑ σ : Equiv.Perm (Fin k),read193 ![u,v] H 0 (e.trans σ.symm) ![i,j] K := by
    funext z
    simp only [symSlots,read193,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,
      mul_left_comm _ (((k.factorial:ℝ)⁻¹:ℝ):ℂ),←mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    rfl
  rw [r]
  exact permutation_average_bound _ (fun _ => h _)

theorem reassemble194 (H : Mat) (B ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ)
    (u v : Sh) (i c : Bool) {b : ℝ}
    (h : ∀ t,∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
      size193 ![u,v] H 0 e ![i,c] (v191 H B ξ x (j+1) t)≤b)
    (e : MarkLayout (layerPred j+3) (layerPred j+1)) :
    size193 ![u,v] H 0 e ![i,c] (slabV195 H B ξ x j).val≤
      (Fintype.card (Path191 (j+1)):ℝ)*b := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos.mpr slab_volume_pos
  simp only [size193,slabV195]
  rw [←propagated191,div_le_iff₀ vp,mul_assoc]
  apply average194
  intro f
  have eq : read193 ![u,v] H 0 f ![i,c] (∑ t,v191 H B ξ x (j+1) t)=
      fun z => ∑ t,read193 ![u,v] H 0 f ![i,c] (v191 H B ξ x (j+1) t) z := by
    funext z
    simp only [read193,Finset.sum_apply,mul_sum]
    exact sum_comm
  rw [eq]
  simpa only [card_univ] using coeff_sum univ
    (fun t => read193 ![u,v] H 0 f ![i,c] (v191 H B ξ x (j+1) t)) _
    (fun t _ => (div_le_iff₀ vp).mp (h t f))

end
end SlabHeat3D.EulerSum
