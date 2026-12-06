import SlabHeat3D.FullTripleIntegral
import SlabHeat3D.RaiseAverage
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem layer_smul (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ) (z : ℂ) (K : ComplexSlots J k) :
    layerIntegral B R w (z • K)=z • layerIntegral B R w K := by
  funext v
  rw [Pi.smul_apply,smul_eq_mul,layer_apply B hw,layer_apply B hw,←integral_const_mul]
  apply integral_congr_ae; filter_upwards with t
  simp only [propagateSlots,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem layer_sum {X : Type*} [Fintype X] (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : X → ComplexSlots J k) :
    layerIntegral B R w (∑ i,K i)=∑ i,layerIntegral B R w (K i) := by
  funext v
  rw [layer_apply B hw,sum_apply]
  simp_rw [propagate_sum,sum_apply,mul_sum,layer_apply B hw]
  exact integral_finset_sum _ (fun i _ =>
    (weighted_cont_mem hw (propagate_continuous B (K i) v)).integrable (by norm_num))

theorem layer_permute (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    layerIntegral B R w (K ∘ slotPerm p)=layerIntegral B R w K ∘ slotPerm p := by
  funext v
  simp only [Function.comp_apply,layer_apply B hw,propagate_perm]

theorem layer_average (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J k) :
    layerIntegral B R w (symSlots K)=symSlots (layerIntegral B R w K) := by
  simp only [symSlots,layer_smul B hw,layer_sum B hw,layer_permute B hw]

theorem layer_raise (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J (k+1)) :
    layerIntegral B R w (complexRaise B⁻¹ K)=
      ((-((k:ℝ)+1):ℝ):ℂ) • symSlots (layerIntegral B R w (rawRise B⁻¹ (symSlots K))) := by
  rw [raise_average,layer_smul B hw,layer_average B hw]

end
end SlabHeat3D
