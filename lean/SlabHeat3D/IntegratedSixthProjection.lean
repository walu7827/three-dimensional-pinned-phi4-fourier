import SlabHeat3D.IntegratedForceLower
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
open scoped ComplexConjugate
local notation "cH" => hartreeProfile n M hν hg he hs
variable {R : ℝ} {w : ℝ → ℂ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- R13 (110) with the time weight allowed by R21 (181). -/
def weightedSecondCollision (V : Mat) (c : Field n M) (R : ℝ) (w : ℝ → ℂ) (f : Ph → ℂ)
    (x : Ph) := ∫ t in Icc 0 R,w t*secondCollision V c f t x

theorem integrated_sixth_projection (hw : MemLp w 2 μ) (K : ComplexSlots J 2) :
    (∀ x,Integrable (fun t => w t*secondCollision U cH (energyAppellTensor U ρ K) t x) μ) ∧
    IsTopWickProjection U (weightedSecondCollision U cH R w (energyAppellTensor U ρ K))
      (complexRaise U⁻¹ (layerIntegral U R w (complexRaise U⁻¹ K))) := by
  let L := complexRaise U⁻¹ K
  let A := layerIntegral U R w L
  let f := hartreePerturbation cH (energyAppellTensor U ρ K)
  let p := energyAppellTensor U ρ L
  have h : f-p ∈ phasePolys n M 3 :=
    (harmonic_force_rise hν hg he hs (K:=K) (f:=energyAppellTensor U ρ K)
      (harmonic_projection_of_lower hν hg he hs (by rw [sub_self]; exact Submodule.zero_mem _))).1
  obtain ⟨q,hq,i⟩ := integrated_force_lower hν hg he hs hw h
  have j : HasIntegratedForce U cH R w p (hartreePerturbation cH (energyAppellTensor U ρ A)) :=
    integrated_wick_force hν hg he hs hw L
  have b := integrated_force_add hν hg he hs (phase_polys_mono (show 3≤4 by decide) h)
    (wick_tensor_mem _ _ L) i j
  rw [sub_add_cancel] at b
  refine ⟨fun x => (b x).1,harmonic_projection_of_lower hν hg he hs ?_⟩
  have e : weightedSecondCollision U cH R w (energyAppellTensor U ρ K)=
      q+hartreePerturbation cH (energyAppellTensor U ρ A) := funext fun x => (b x).2
  rw [e,add_sub_assoc]
  exact Submodule.add_mem _ hq (harmonic_force_rise hν hg he hs (K:=A)
    (f:=energyAppellTensor U ρ A)
    (harmonic_projection_of_lower hν hg he hs (by rw [sub_self]; exact Submodule.zero_mem _))).1

/-- R15 (129)–(130) with an L² weight. This is the same coefficient
that enters the first true Appell read of R21. -/
theorem integrated_labelled_sixth (V : Mat) (hw : MemLp w 2 μ) {H : J → J → ℂ}
    (sym : ∀ a b,H a b=H b a) :
    Integrable (fun t => w t • symSlots (labelledSixth V H t)) μ ∧
    (∫ t,w t • symSlots (labelledSixth V H t) ∂μ)=
      complexRaise V⁻¹ (layerIntegral V R w (complexRaise V⁻¹ (halfSlots H))) := by
  let A := (complexRaiseMap (k:=3) V⁻¹).toContinuousLinearMap
  let K := complexRaise V⁻¹ (halfSlots H)
  have i := weighted_propagation_integrable V hw K
  have e : (fun t => w t • symSlots (labelledSixth V H t))=
      fun t => A (w t • propagateSlots V t K) := by
    funext t
    rw [←labelled_sixth_eq V sym,map_smul]
    rfl
  rw [e]
  exact ⟨A.integrable_comp i,A.integral_comp_comm i⟩

/-- X₁ is used with the true Gibbs law in appellStart. Here the same
array is identified by orthogonal projection under the reference law. -/
theorem first_layer_projection (D : ℕ → ℝ) (ξ : ℝ)
    (hw : MemLp w 2 (volume.restrict (Icc 0 (D 0)))) (K : ComplexSlots J 2) :
    IsTopWickProjection U
      (weightedSecondCollision U cH (D 0) (fun t => w t*portPhase ξ t) (energyAppellTensor U ρ K))
      (nextLayerX U D (paperWeights D w ξ) K 1) :=
  (integrated_sixth_projection hν hg he hs (paper_weight_mem ξ hw 0) K).2

/-- The sixth part of D_F in (110), with its original unweighted
time interval and phase. The fourth part is a separate term. -/
theorem harmonic_D_sixth (R ξ : ℝ) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) :
    IsTopWickProjection U (weightedSecondCollision U cH R (portPhase ξ)
      (energyAppellTensor U ρ (halfSlots H)))
      (∫ t in Icc 0 R,portPhase ξ t • symSlots (labelledSixth U H t)) := by
  have hw : MemLp (portPhase ξ) 2 (volume.restrict (Icc 0 R)) := by
    simpa only [one_mul] using weighted_cont_mem (R:=R) (memLp_const (1:ℂ)) (phase_cont ξ)
  rw [(integrated_labelled_sixth U hw sym).2]
  exact (integrated_sixth_projection hν hg he hs hw _).2

end
end SlabHeat3D
