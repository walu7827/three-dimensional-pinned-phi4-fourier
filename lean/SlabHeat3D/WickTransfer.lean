import SlabHeat3D.WickStep
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

private theorem wick_transfer (v : J → ℝ) {f g p q : Ph → ℝ}
    (a : WickStep (D v) f g) (b : WickStep (D v) p q) :
    (∫ x,f x*(chartRead U v x*p x-q x) ∂ρ)=∫ x,g x*p x ∂ρ := by
  have h := record_parts hν he hs v (a.mul b).growth
  simp_rw [(a.mul b).value] at h
  have i : Integrable (fun x => f x*q x) ρ := harmonic_integrable hν oneSpring he hs (a.growth.mul b.next)
  have j : Integrable (fun x => g x*p x) ρ :=
    harmonic_integrable hν oneSpring he hs (a.next.mul b.growth)
  have k : Integrable (fun x => f x*p x*chartRead U v x) ρ :=
    harmonic_integrable hν oneSpring he hs
      ((a.growth.mul b.growth).mul (chartRead U v).hasTemperateGrowth)
  rw [integral_add j i] at h
  simp_rw [show ∀ x,f x*(chartRead U v x*p x-q x)=
    f x*p x*chartRead U v x-f x*q x from fun x => by ring]
  rw [integral_sub k i,h,add_sub_cancel_right]

/-- Pair with the cubic Wick factor on the initial side. Each Gaussian
integration by parts removes one of its three labelled slots. -/
theorem wick_three_transfer (v : J → ℝ) {f g p q : Ph → ℝ}
    (a : WickStep (D v) f g) (b : WickStep (D v) g p) (c : WickStep (D v) p q) :
    (∫ x,f x*((chartRead U v x)^3-3*(v ⬝ᵥ v)*chartRead U v x) ∂ρ)=∫ x,q x ∂ρ := by
  let Z := chartRead U v
  let r := v ⬝ᵥ v
  have z : WickStep (D v) Z (fun _ => r) :=
    (WickStep.linear _ Z).replace (fun _ => chart_read_direction hν he hs v v)
  have z2 : WickStep (D v) (fun x => Z x*Z x-r) (fun x => 2*r*Z x) :=
    ((z.mul z).sub (.constant _ r)).replace (fun x => by ring)
  have e (x) : Z x^3-3*r*Z x=Z x*(Z x*Z x-r)-2*r*Z x := by ring
  change (∫ x,f x*(Z x^3-3*r*Z x) ∂ρ)=_
  simp_rw [e]
  rw [wick_transfer hν he hs v a z2,wick_transfer hν he hs v b z]
  have h := record_parts hν he hs v c.growth
  simp_rw [c.value] at h
  exact h

end
end SlabHeat3D
