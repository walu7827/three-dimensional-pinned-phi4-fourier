import SlabHeat3D.NativeReturn
import SlabHeat3D.MomentumWindow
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

def tangentRate (ε : ℝ) (c : Field n M) (x : Phase n M) (i : I) :=
  (-3*ε)*(x.1 i^2-c i)

def tangentKick (ε : ℝ) (c : Field n M) (x y : Phase n M) (i : I) :=
  tangentRate ε c x i*y.1 i

theorem tangent_split (ν g ε : ℝ) (c : Field n M) (x y : Phase n M) :
    fderiv ℝ (slabDrift ν g ε) x y=
      referenceDrift (hartreeMatrix ν g ε c) y+(0,tangentKick ε c x y) := by
  have a := physical_drift_split ν g 0 y
  simp only [zero_mul,show (fun _ : I => (0:ℝ))=(0:Field n M) from rfl,
    Prod.mk_zero_zero,sub_zero] at a
  rw [slabDrift_tangent,←a]
  apply Prod.ext
  · exact sub_zero _ |>.trans (add_zero _).symm
  funext i
  change -positionD i (energy ν g 0) y-friction i*y.2 i-3*ε*(x.1 i)^2*y.1 i=
    (-(hartreeMatrix ν g ε c *ᵥ y.1) i-friction i*y.2 i)+tangentKick ε c x y i
  rw [physical_harmonic_stiffness_force]
  simp only [hartreeMatrix,add_mulVec,mulVec_diagonal,Pi.add_apply,tangentKick,tangentRate]
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

theorem encoded_tangent (x y : Phase n M) :
    encodePhase U (fderiv ℝ (slabDrift ν g ε) x y)=
      slabLinear U (encodePhase U y)+kickVector (tangentKick ε C₀ x y) := by
  have e := decode_drift hν hg he hs (encodePhase U y)
  rw [decode_encode hν hg he hs] at e
  rw [tangent_split ν g ε C₀,map_add]
  change encodePhase U (referenceDrift H₀ y)+_=_
  rw [←e,encode_decode hν hg he hs,encode_chart,encode_chart,kick_chart]

variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)

def tangentPath (z : Ω) (b : I) (T : ℝ≥0) :=
  extendRecord (firstInitial hν hg he T z.2 (momentumDirection b) z.1)

theorem tangent_path_continuous (z : Ω) (b : I) (T : ℝ≥0) :
    Continuous (tangentPath hν hg he z b T) := extend_record_cont _

theorem tangent_path_integral (z : Ω) (b : I) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
    let Y := tangentPath hν hg he z b T
    Y t=momentumDirection b+(∫ r in (0:ℝ)..t,
      fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 z r) (Y r)) :=
  (extend_record_at _ (⟨t,ht⟩ : H)).trans
    (initial_variations hν hg he z.2 (momentumDirection b) z.1 (⟨t,ht⟩ : H)).1


end
end SlabHeat3D
