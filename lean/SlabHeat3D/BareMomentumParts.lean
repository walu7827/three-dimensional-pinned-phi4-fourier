import SlabHeat3D.BareGaussianLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

private theorem rechart_direction (V : Matrix I I ℝ) (i : I) :
    bareRechart ν V (momentumDirection i)=momentumDirection i := by
  simp only [bareRechart,ContinuousLinearMap.comp_apply,encode_chart]
  change decodeEnergy U⁻¹ (energyChart V (0,Pi.single i 1))=_
  change (U⁻¹ *ᵥ ((V *ᵥ (0 : Field n M))),(Pi.single i 1 : Field n M))=(0,Pi.single i 1)
  rw [mulVec_zero,mulVec_zero]

theorem bare_momentum_real (ν : ℝ) (i : I) {f : Ph → ℝ} (h : TG f) :
    (∫ x,fderiv ℝ f x (momentumDirection i) ∂bareLaw ν)=
      ∫ x,x.2 i*f x ∂bareLaw ν := by
  have s : (3:ℝ)*0<1^4 := by norm_num
  let V := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) s
  let A := bareRechart ν V
  have m := (bare_rechart_map (n:=n) (M:=M) ν s).hasLaw
  have p := harmonic_parts zero_lt_one zero_le_one (le_refl (0:ℝ)) s (.inr i)
    (h.comp A.hasTemperateGrowth)
  have d (x : Ph) : fderiv ℝ f (A x) (momentumDirection i)=
      energyPartial V⁻¹ (.inr i) (f ∘ A) x := by
    rw [←energy_momentum_partial zero_lt_one zero_le_one (le_refl (0:ℝ)) s,momentumD,
      ((h.1.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,rechart_direction]
  rw [←m.integral_comp (phase_direction_temperate h (momentumDirection i)).1.continuous.aestronglyMeasurable,
    ←m.integral_comp (f:=fun x : Ph => x.2 i*f x) ((phase_momentum_temperate i).mul h).1.continuous.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae (ae_of_all _ d)) (p.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,bareRechart,ContinuousLinearMap.comp_apply,encode_chart,A,V]
  exact mul_comm _ _

theorem bare_momentum_parts (ν : ℝ) (i : I) {f : Ph → ℂ} (h : TG f) :
    (∫ x,fderiv ℝ f x (momentumDirection i) ∂bareLaw ν)=
      ∫ x,(x.2 i:ℂ)*f x ∂bareLaw ν := by
  have a := bare_integrable ν (bare_direction_growth h (momentumDirection i))
  have b : Integrable (fun x => (x.2 i:ℂ)*f x) (bareLaw ν) := bare_integrable ν
    ((Complex.ofRealCLM.hasTemperateGrowth.comp (phase_momentum_temperate i)).mul h)
  have e (P : ℂ →L[ℝ] ℝ) :
      P (∫ x,fderiv ℝ f x (momentumDirection i) ∂bareLaw ν)=
        P (∫ x,(x.2 i:ℂ)*f x ∂bareLaw ν) := by
    rw [←P.integral_comp_comm a,←P.integral_comp_comm b]
    have d (x : Ph) : P (fderiv ℝ f x (momentumDirection i))=
        fderiv ℝ (P ∘ f) x (momentumDirection i) := by
      rw [(P.hasFDerivAt.comp x (h.1.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    simp_rw [d]
    rw [bare_momentum_real ν i (P.hasTemperateGrowth.comp h)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simpa only [Function.comp_apply,Complex.real_smul,smul_eq_mul] using (P.map_smul (x.2 i) (f x)).symm)
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

end
end SlabHeat3D
