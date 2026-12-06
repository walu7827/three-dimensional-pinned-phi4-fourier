import SlabHeat3D.Cross198Estimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory PacketTopology Fin.CommRing
open scoped Matrix
set_option synthInstance.maxSize 8192
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)

variable (A : Matrix (Site n M) (Site n M) ℝ) (B ξ : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "R₀" => growingWindows B n
local notation "w" => paperWeights (growingWindows B n) (fun _ => 1) ξ

theorem position_sym198 (c : ℂ) (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → J) :
    (c • action197 (k:=3) A 0 false (layerY A R₀ w x 1)) (slotPerm σ u)=
      (c • action197 (k:=3) A 0 false (layerY A R₀ w x 1)) u := by
  have h : layerY A R₀ w x 1 ∘ slotPerm σ=layerY A R₀ w x 1 := by
    have hw := paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) 0
    have e := layer_permute A hw (nextLayerX A R₀ w x 0) σ
    have t : nextLayerX A R₀ w x 0 ∘ slotPerm σ=nextLayerX A R₀ w x 0 :=
      funext (next_layer_symmetric A R₀ w x 0 σ)
    exact e.symm.trans (congrArg (layerIntegral A (R₀ 0) (w 0) (k:=4)) t)
  have b := perm_action197 (k:=3) A 0 false σ (layerY A R₀ w x 1)
  rw [h] at b
  exact congrArg (c*·) (congrFun b.symm u)

theorem sum_size198 {ι : Type} [Fintype ι] (Y₀ : ι → ComplexSlots J k) :
    layerSize (∑ t,Y₀ t)≤∑ t,layerSize (Y₀ t) := by
  simp only [layerSize,←sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem birth_size198 (hn : 0<n) {b : ℝ}
    (h : ∀ t,layerSize (u191 A B ξ x 1 t)≤b) :
    layerSize (nextLayerX A R₀ w x 1)≤Real.sqrt n*((Fintype.card (Path191 2):ℝ)*b) := by
  have z := (normalized191 A B ξ x 1).2
  rw [pow_one] at z
  have ne : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
  rw [←smul_inv_smul₀ ne (nextLayerX A R₀ w x 1),←z,smul_layer_size,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (sym_layer_size _).trans ((sum_size198 _).trans (by
    simpa using sum_le_sum (s:=univ) (fun t _ => h t)))

end
end SlabHeat3D.EulerSum
