import SlabHeat3D.BulkFejer
import SlabHeat3D.SmoothBulkHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) {B : ℝ} (hb : 0≤B) (η : ℝ)
local notation "A" => (fun n => bulkHessian (U n) (packetHessian (wrappedWindow g n) f) B (η/n))
include scale hm hg hf hb

/-- R13 (113) in the ordered sense of R6 (51). The same bounded Fejér
polynomials approximate the two-branch matrix symbol and the original
board Hessian. For each fixed order the size limit exists. -/
theorem smooth_bulk_approximation :
    let P := bulkFejer ν B η f
    let D := fun j x u v => branchMatrix (reflectedBulkSymbol ν B η f) x u v-slabSymbol (P j) x u v
    Tendsto (fun j => matrixSymbolEnergy (D j)) atTop (𝓝 0) ∧
      Tendsto (fun j => limsup (fun n => hsDistance (A n) (slabQuantize (P j))) atTop)
        atTop (𝓝 0) := by
  intro P D
  obtain ⟨G,b⟩ := packet_symbol_bounded f.continuous
  have u := fun x hx => (b x hx).trans (le_abs_self G)
  let K := 2*(B*|G|)
  obtain ⟨bound,lim⟩ := bulk_fejer_comparison hν η hb (abs_nonneg G) u f.continuous
  have t := fun j => smooth_bulk_hs hν he hs scale hm g hg f hf hb η (P j)
  have major (j) : ∀ᵐ q ∂frameLaw,‖matrixEnergyDensity (D j) q‖≤4*(K+K)^2 := by
    filter_upwards [bulk_regular_ae] with q h
    have v (a b : Bool) : ‖D j (framePoint q) a b‖^2≤(K+K)^2 := by
      have z := bulk_entry_bound hν η hb (abs_nonneg G) u a b (framePoint q)
      rw [bulkEntry,indicator_of_mem h] at z
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add z (bound j _ a b))) _
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤matrixEnergyDensity _ _ from
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [matrixEnergyDensity,Fintype.sum_bool]
    linarith only [v true true,v true false,v false true,v false false]
  have a : ∀ᵐ q ∂frameLaw,Tendsto (fun j => matrixEnergyDensity (D j) q) atTop (𝓝 0) := by
    filter_upwards [lim] with q h
    have v (u v) : Tendsto (fun j => ‖D j (framePoint q) u v‖^2) atTop (𝓝 0) := by
      have z := ((h u v).const_sub
        (branchMatrix (reflectedBulkSymbol ν B η f) (framePoint q) u v)).norm.pow 2
      rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at z
      exact z
    simpa only [matrixEnergyDensity,Fintype.sum_bool,add_zero] using
      ((v true true).add (v true false)).add ((v false true).add (v false false))
  have e : Tendsto (fun j => matrixSymbolEnergy (D j)) atTop (𝓝 0) := by
    have z := tendsto_integral_of_dominated_convergence (fun _ => 4*(K+K)^2)
      (fun j => (t j).1.aestronglyMeasurable) (integrable_const _) major (f:=fun _ => 0) a
    rw [integral_zero] at z
    exact z
  refine ⟨e,?_⟩
  have z := e.sqrt
  rw [Real.sqrt_zero] at z
  exact z.congr fun j => (t j).2.sqrt.limsup_eq.symm

end
end SlabHeat3D
