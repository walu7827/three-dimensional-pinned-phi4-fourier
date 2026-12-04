import SlabHeat3D.TangentForce
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)

open scoped ContDiff

def actualField (ν g ε : ℝ) (z : Ω) (p : P) := (microPath ν g ε 0 z p.1).1 p.2

def fieldRate (ε : ℝ) (c : Field n M) (x : P → ℝ) (r : ℝ) (i : I) :=
  (-3*ε)*(x (r,i)^2-c i)

include hν hg he in
theorem actual_field_cont (z : Ω) (i : I) : Continuous (fun t => actualField ν g ε z (t,i)) :=
  (continuous_apply i).comp (actual_path_continuous hν hg he z).fst

omit [NeZero M] in
theorem rate_cont {x : P → ℝ} (h : ∀ i, Continuous (fun t => x (t,i)))
    (ε : ℝ) (c : Field n M) : Continuous (fieldRate ε c x) :=
  continuous_pi fun i => continuous_const.mul (((h i).pow 2).sub continuous_const)

def tangentSource (z : Ω) (b : I) (T : ℝ≥0) (r : ℝ) :=
  tangentKick ε C₀ (microPath ν g ε 0 z r) (tangentPath hν hg he z b T r)

theorem tangent_source_cont (z : Ω) (b : I) (T : ℝ≥0) :
    Continuous (tangentSource hν hg he hs z b T) :=
  continuous_pi fun i => (((continuous_apply i).comp
    (rate_cont (actual_field_cont hν hg he z) ε C₀))).mul
    ((continuous_apply i).comp (tangent_path_continuous hν hg he z b T).fst)

theorem tangent_duhamel (z : Ω) (b : I) {t : ℝ} (ht : t∈Icc 0 (T:ℝ)) :
    tangentPath hν hg he z b T t=hartreeState U U⁻¹ t (momentumDirection b)+
      decodePhase U⁻¹ (linearConvolution (slabLinear U)
        (fun r => kickVector (tangentSource hν hg he hs z b T r)) t) := by
  let Y := tangentPath hν hg he z b T
  let D := slabLinear U
  let f := fun r => kickVector (tangentSource hν hg he hs z b T r)
  have c := tangent_path_continuous hν hg he z b T
  have a : Continuous (fun r => fderiv ℝ (slabDrift ν g ε)
      (microPath ν g ε 0 z r) (Y r)) :=
    (((smooth_slabDrift ν g ε).fderiv_right (m:=∞) (by simp)).continuous.comp
      (actual_path_continuous hν hg he z)).clm_apply c
  have k := linear_duhamel D f
    (kick_vector_continuous.comp (tangent_source_cont hν hg he hs z b T))
    (encodePhase U (momentumDirection b)) (w:=fun _ => 0) continuous_const
    ((encodePhase U).continuous.comp c) (T:=(T:ℝ)) (by
      intro s hs'
      have e := congrArg (encodePhase U) (tangent_path_integral hν hg he z b hs')
      rw [map_add,←(encodePhase U).intervalIntegral_comp_comm (a.intervalIntegrable 0 s)] at e
      simp_rw [encoded_tangent hν hg he hs] at e
      rw [sub_self,add_zero]
      exact e)
  have e := congrArg (decodePhase U⁻¹) (k ht)
  change decodePhase U⁻¹ (encodePhase U (Y t))=decodePhase U⁻¹
    (forcedState D (encodePhase U (momentumDirection b)) (fun _ => 0) t+linearConvolution D f t) at e
  rw [decode_encode hν hg he hs,forced_convolution _ _ _ continuous_const] at e
  simp only [sub_self,map_zero,intervalIntegral.integral_zero,add_zero,map_add,encode_chart] at e
  exact e


end
end SlabHeat3D
