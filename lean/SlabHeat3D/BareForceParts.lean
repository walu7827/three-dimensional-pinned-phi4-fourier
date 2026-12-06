import SlabHeat3D.BareEndpointDerivative
import SlabHeat3D.BareForceAdjoint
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

/-- Both correlations in R9 (78) are per site and complex bilinear.
There is no momentum reversal in either slot. -/
def bareWorkPair (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) (n M : ℕ) [NeZero M] :=
  (∫ x : Phase n M,bareForce ν h X x*bareForce ν f X (bareState ν t x) ∂bareLaw ν)/
    (slabVolume n M:ℂ)

def bareEndpointPair (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) (n M : ℕ) [NeZero M] :=
  (∫ x : Phase n M,bareEndpoint ν h f X t x ∂bareLaw ν)/(slabVolume n M:ℂ)

theorem bare_endpoint_growth (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) :
    TG (bareEndpoint (n:=n) (M:=M) ν h f X t) :=
  (bare_quartic_growth ν).mul ((bare_quadratic_growth ν h X).mul
    (bare_flow_growth ν t (bare_force_growth ν f X)))

theorem bare_force_sample (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) :
    (∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)=
      ∫ x : Ph,bareQuadratic ν h X x*bareSecondForce ν f X t x ∂bareLaw ν := by
  have c : TG (fun x : Ph => bareQuadratic ν h X x*bareSecondForce ν f X t x) :=
    (bare_quadratic_growth ν h X).mul (bare_second_growth ν f X t)
  exact (bare_sample_map ν).hasLaw.integral_comp c.1.continuous.aestronglyMeasurable

/-- Differentiability is part of the identity, so the totalized Lean
derivative cannot hide an unproved interchange with expectation. -/
theorem bare_parts_deriv (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    HasDerivAt (fun s => bareEndpointPair ν h f X s n M)
      ((∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ)+
        bareWorkPair ν h f X t n M) t := by
  have a := bare_force_adjoint ν (bare_quadratic_growth (n:=n) (M:=M) ν h X)
    (bare_flow_growth ν t (bare_force_growth ν f X))
  rw [bare_force_sample,bareWorkPair,←add_div,bareSecondForce]
  rw [a]
  apply ((bare_endpoint_deriv (n:=n) (M:=M) hν h f X t).div_const (slabVolume n M:ℂ)).congr_deriv
  simp only [bareForce]
  ring

/-- R9 (78) before the size limit, on exactly the finite board of (77). -/
theorem bare_force_parts (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    (∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ)=
      -bareWorkPair ν h f X t n M+
        deriv (fun s => bareEndpointPair ν h f X s n M) t := by
  rw [(bare_parts_deriv hν h f X t).deriv]
  ring

end
end SlabHeat3D
