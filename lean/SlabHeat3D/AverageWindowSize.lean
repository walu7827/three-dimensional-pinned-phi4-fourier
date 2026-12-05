import SlabHeat3D.LayerSourceIdentity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "W" => paperWeights R w ξ
local notation "Y" => layerY U R W K
local notation "X" => nextLayerX U R W K

local notation "D₀" => timeSize (R 0) w
variable {c C D : ℝ}

theorem layer_weights_agree (B : Mat) (a b : ℕ → ℝ → ℂ) (j : ℕ)
    (h : ∀ i<j,a i=b i) : layerY B R a K j=layerY B R b K j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layerY,layerY,h j (by omega),ih (fun i hi => h i (by omega))]

/-- Replace only the final triangle by its phase. All earlier
integrals, including the arbitrary first weight, are unchanged. -/
theorem mean_layer_size (control : LayerControl U D c)
    {j : ℕ} (hj : 0<j) (first : 0<R 0)
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (dur : ∀ i ∈ Set.Ico 1 (j+1),1≤R i) (mono : AntitoneOn R (Set.Ico 1 (j+1)))
    (win : (∑ i ∈ range (j+1),R i)≤D) :
    layerSize (layerMean U (R j) ξ (X j))≤
      layerFactor c (j+1)*laterProduct R j*D₀*layerSize K/Real.sqrt (R j) := by
  obtain ⟨pr,windows⟩ := paper_layer_windows ξ R w hj first hw dur mono
  let a := fun i => if i=j then portPhase ξ else W i
  have wa : layerWindows R a (R j) (j+1) := by
    intro i hi
    by_cases eq : i=j
    · subst i
      have m : MemLp (portPhase ξ) 2 (volume.restrict (Icc 0 (R j))) := by
        rw [memLp_two_iff_integrable_sq_norm (phase_cont ξ).aestronglyMeasurable]
        simp only [port_phase_unit,one_pow]
        exact integrable_const _
      rw [show a j=portPhase ξ from if_pos rfl]
      exact ⟨pr,m,fun _ => ⟨le_rfl,ae_of_all _ fun t => (port_phase_unit _ _).le⟩⟩
    · rw [show a i=W i from if_neg eq]
      exact windows i hi
  have y := layer_weights_agree R K U a W j (fun i hi => if_neg hi.ne)
  have b := (layer_grade_inputs control K (Nat.succ_pos j) pr wa win).2
  rw [layerY,y,show a j=portPhase ξ from if_pos rfl,show a 0=W 0 from if_neg hj.ne,
    (first_weight_sizes R w ξ).1,later_product_step R hj] at b
  rw [layerMean,smul_layer_size,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr]
  apply (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr pr.le)).trans_eq
  have p := Real.sqrt_pos_of_pos pr
  field_simp
  rw [Real.sq_sqrt pr.le]
  ring

theorem mean_layer_symmetric {j : ℕ} (hj : 0<j) (hr : 0<R j)
    (hy : Y (j+1) ∈ symmetricTensors J (layerPred (j+1)+1)) :
    layerMean U (R j) ξ (X j) ∈ symmetricTensors J (layerPred (j+1)+1) := by
  have a := triangle_generator (k:=layerPred (j+1)) U hr ξ (X j)
  dsimp only at a
  rw [←later_triangle hν hg he ξ hs R w K hj] at a
  rw [sub_eq_iff_eq_add.mp a.symm]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (harmonicTensor U ⟨_,hy⟩).property (Submodule.smul_mem _ _ hy))
    (next_layer_symmetric U R W K j)

end
end SlabHeat3D
