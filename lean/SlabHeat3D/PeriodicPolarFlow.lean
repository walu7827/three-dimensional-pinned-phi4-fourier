import SlabHeat3D.PeriodicGridDrift
import SlabHeat3D.PolarSymbolMass
import SlabHeat3D.PhysicalImageFields
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

def lineRate (w : ℝ) (s : Bool) : ℂ := -Complex.I*(waveSign s:ℂ)*w

def energyComponent (w : ℝ) (s : Bool) (y : Bool → ℂ) :=
  conj (energyPolar s false)*(w*y false)+conj (energyPolar s true)*y true

private theorem component_derivative (w : ℝ) (s : Bool) (q p : ℂ) :
    conj (energyPolar s false)*(w*p)+conj (energyPolar s true)*(-(w:ℂ)^2*q)=
    lineRate w s*(conj (energyPolar s false)*(w*q)+conj (energyPolar s true)*p) := by
  cases s <;> simp [energyPolar,lineRate,waveSign] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem scalar_phase {f : ℝ → ℂ} (r : ℂ)
    (h : ∀ t,HasDerivAt f (r*f t) t) (u : ℝ) :
    f u=Complex.exp (r*u)*f 0 := by
  have z (t : ℝ) : HasDerivAt (fun a : ℝ => Complex.exp (r*((u:ℂ)-a))*f a) 0 t := by
    have d := (((hasDerivAt_id' t).ofReal_comp.const_sub (u:ℂ)).const_mul r).cexp.mul (h t)
    apply d.congr_deriv
    push_cast
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (z t).differentiableAt)
    (fun t => (z t).deriv) u 0
  simpa using e

include hν in
theorem periodic_component (v : J → ℝ) (k : SlabGrid n M) (s : Bool) (u : ℝ) :
    energyComponent (ω k) s (realGrid (shortCov B 0 u *ᵥ v) k)=
      Complex.exp (lineRate (ω k) s*u)*
        energyComponent (ω k) s (realGrid (shortChart B⁻¹ *ᵥ v) k) := by
  let f := fun t => realGrid (shortCov B 0 t *ᵥ v) k
  have d (t : ℝ) := periodic_grid_deriv hν v k t
  have p (t : ℝ) : HasDerivAt (fun r => energyComponent (ω k) s (f r))
      (lineRate (ω k) s*energyComponent (ω k) s (f t)) t := by
    apply ((((d t).1.const_mul (ω k:ℂ)).const_mul (conj (energyPolar s false))).add
      ((d t).2.const_mul (conj (energyPolar s true)))).congr_deriv
    exact component_derivative _ _ _ _
  simpa only [f,shortCov,short_prop_zero,one_mul] using scalar_phase _ p u

end
end SlabHeat3D
