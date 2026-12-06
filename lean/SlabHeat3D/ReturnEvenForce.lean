import SlabHeat3D.ReturnEvenWick
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s
local notation "ρ" => referenceGibbs W
open Matrix

open scoped ComplexConjugate

private theorem even_force {f : Ph → ℂ} (d : Differentiable ℝ f)
    (even : ∀ x,f (-x)=f x) (x : Ph) :
    hartreePerturbation C₀ f (-x)=hartreePerturbation C₀ f x := by
  have h := (d (-x)).hasFDerivAt.comp x (hasFDerivAt_id (𝕜:=ℝ) x).neg
  rw [show f ∘ Neg.neg=f from funext even] at h
  have a := h.unique (d x).hasFDerivAt
  unfold hartreePerturbation
  refine sum_congr rfl fun i _ => ?_
  have b := DFunLike.congr_fun a (momentumDirection i)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at b
  rw [←b]
  simp only [Prod.fst_neg,Pi.neg_apply]
  push_cast
  ring

private theorem even_inputs (A : Quad) (L : ComplexSlots J 2) {t : ℝ} (h : 0≤t) (y : Ph) :
    harmonicTransition W t (fourthInput W A+energyAppellTensor W ρ L) (-y)=
      harmonicTransition W t (fourthInput W A+energyAppellTensor W ρ L) y := by
  have a (z : Ph) : ReadsPolys 4 (fun f => harmonicTransition W t f z) := by
    have r : ReadsPolys 4 (fun g : Ph → ℂ => g z) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact r.harmonic p he s h
  have q := phase_polys_mono (show 2≤4 by decide) (wick_tensor_mem W ρ L)
  rw [(a (-y)).add (fourth_input_poly p he s A) q,(a y).add (fourth_input_poly p he s A) q]
  refine congrArg₂ (·+·) ?_ ?_
  · rw [fourth_input_read p he s A (a (-y)),fourth_input_read p he s A (a y)]
    have ev (u v : J → ℝ) : returnFourth W u v (-y)=returnFourth W u v y := by
      simp only [returnFourth,recordWick,wickLeft,map_neg]
      ring
    simp only [fourth_transition p he s h,ev]
  · rw [harmonic_wick_transition p zero_le_one he s h]
    exact return_even_wick p he s (k:=1) (by norm_num) (propagateSlots W t L) y

theorem return_even_force {A : Quad} (sym : ∀ i j,A i j=A j i) (T ξ : ℝ) (x : Ph) :
    duhamelForce W C₀ T ξ (fourthWick W A) (-x)=duhamelForce W C₀ T ξ (fourthWick W A) x := by
  let L := halfSlots (returnInputMatrix W (forceDiagonal W (fourthWick W A)))
  let Q := energyAppellTensor W ρ L
  have split : hartreePerturbation C₀ (fourthWick W A)=fourthInput W A+Q :=
    sub_eq_iff_eq_add.mp (return_force_split p he s sym)
  unfold duhamelForce
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := ht.1.le
  have d := (phase_polys_growth (harmonic_transition_lower p zero_le_one he s h
    (hartree_perturbation_degree C₀ (wick_tensor_mem W ρ (halfSlots A)))).2).1.differentiable
    (by simp)
  refine congrArg (portPhase ξ t * ·) (even_force p he s (f:=harmonicTransition W t
    (hartreePerturbation C₀ (fourthWick W A))) d ?_ x)
  rw [split]
  exact even_inputs p he s A L h

end
end SlabHeat3D
